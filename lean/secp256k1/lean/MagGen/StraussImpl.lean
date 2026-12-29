import MagGen.Impl

namespace MagGen

open Field Modinv Group Scalar Ecmult Wnaf

structure PrepSt where
  no : Nat
  Z : Fe
  bits : Int
  ps : List PointState
  pre : List Ge
  aux : List Fe

def prep_skip (chk : Bool) (ai : Gej) (ni : Sc) : Option Bool := do
  let nz ← is_zero chk ni
  if nz then pure true else do
    let inf ← gej_is_infinity chk ai
    pure (inf != 0)

def prep_tmp (chk : Bool) (st : PrepSt) (ai : Gej) : Option Gej :=
  if st.no != 0 then gej_rescale chk ai st.Z else pure ai

def prep_aux (chk : Bool) (st : PrepSt) (ai : Gej) (aux_t : List Fe) : Option (List Fe) :=
  if st.no != 0 then do
    let x0 ← lget aux_t 0
    let x ← fe_mul chk x0 ai.z
    lset aux_t 0 x
  else pure aux_t

def prep_wnaf (chk : Bool) (ni : Sc) : Option ((Nat → Int) × Int × (Nat → Int) × Int) := do
  let (na_1, na_lam) ← split_lambda chk ni
  let (w1, b1) ← ecmult_wnaf_small chk (fun _ => 0) 129 na_1 WINDOW_A
  let (wl, bl) ← ecmult_wnaf_small chk (fun _ => 0) 129 na_lam WINDOW_A
  vcheck chk (decide (b1 ≤ 129))
  vcheck chk (decide (bl ≤ 129))
  pure (w1, b1, wl, bl)

def prep_add (chk : Bool) (st : PrepSt) (ai : Gej) (ni : Sc) : Option PrepSt := do
  let (w1, b1, wl, bl) ← prep_wnaf chk ni
  let tmp ← prep_tmp chk st ai
  let (pre_t, aux_t, Z) ← odd_multiples_table chk (TABLE_SIZE WINDOW_A)
    (List.replicate (TABLE_SIZE WINDOW_A) default) (List.replicate (TABLE_SIZE WINDOW_A) default) tmp
  let aux_t ← prep_aux chk st ai aux_t
  pure ⟨st.no + 1, Z, max_bits (max_bits st.bits b1) bl, st.ps ++ [⟨w1, wl, b1, bl⟩], st.pre ++ pre_t, st.aux ++ aux_t⟩

def prep_point (chk : Bool) (st : PrepSt) (ai : Gej) (ni : Sc) : Option PrepSt := do
  let skip ← prep_skip chk ai ni
  if skip then pure st else prep_add chk st ai ni

def prep_loop (chk : Bool) (a : List Gej) (na : List Sc) : Nat → Nat → PrepSt → Option PrepSt
  | 0, _, st => pure st
  | k + 1, np, st =>
    if np < a.length then do
      let ai ← lget a (np : Int)
      let ni ← lget na (np : Int)
      let st ← prep_point chk st ai ni
      prep_loop chk a na k (np + 1) st
    else pure st

def beta_loop_n (chk : Bool) (pre : List Ge) (len : Nat) : Nat → Nat → List Fe → Option (List Fe)
  | 0, _, aux => pure aux
  | fuel + 1, j, aux =>
    if j < len then do
      let p ← lget pre (j : Int)
      let x ← fe_mul chk p.x const_beta
      let aux ← lset aux j x
      beta_loop_n chk pre len fuel (j + 1) aux
    else pure aux

def slice8 {α : Type} (l : List α) (np : Nat) : List α := (l.drop (TABLE_SIZE WINDOW_A * np)).take (TABLE_SIZE WINDOW_A)

def tab_ctx (st : PrepSt) (np : Nat) (wg1 wg128 : Nat → Int) (bg1 bg128 : Int) : LoopCtx :=
  ⟨1, slice8 st.pre np, slice8 st.aux np, st.ps.getD np ⟨fun _ => 0, fun _ => 0, 0, 0⟩, wg1, wg128, bg1, bg128, st.Z⟩

def pts_loop (chk : Bool) (st : PrepSt) (wg1 wg128 : Nat → Int) (bg1 bg128 : Int) (i : Int) :
    Nat → Nat → Gej → Option Gej
  | 0, _, r => pure r
  | k + 1, np, r =>
    if np < st.no then do
      let c := tab_ctx st np wg1 wg128 bg1 bg128
      let r ← add_a1 chk c i r
      let r ← add_al chk c i r
      pts_loop chk st wg1 wg128 bg1 bg128 i k (np + 1) r
    else pure r

def step_n (chk : Bool) (st : PrepSt) (wg1 wg128 : Nat → Int) (bg1 bg128 : Int) (i : Int) (r : Gej) : Option Gej := do
  let (r, _) ← gej_double_var chk r none
  let r ← pts_loop chk st wg1 wg128 bg1 bg128 i st.no 0 r
  let c : LoopCtx := ⟨0, [], [], ⟨fun _ => 0, fun _ => 0, 0, 0⟩, wg1, wg128, bg1, bg128, st.Z⟩
  let r ← add_g1 chk c i r
  add_g128 chk c i r

def loop_n (chk : Bool) (st : PrepSt) (wg1 wg128 : Nat → Int) (bg1 bg128 : Int) : Nat → Gej → Option Gej
  | 0, r => pure r
  | k + 1, r => do
    let r ← step_n chk st wg1 wg128 bg1 bg128 k r
    loop_n chk st wg1 wg128 bg1 bg128 k r

def tabs_pre (chk : Bool) (st : PrepSt) : Option (List Ge) :=
  if st.no != 0 then ge_table_set_globalz chk st.pre st.aux else pure st.pre

def tabs_n (chk : Bool) (st : PrepSt) : Option PrepSt := do
  let pre ← tabs_pre chk st
  let aux ← beta_loop_n chk pre (TABLE_SIZE WINDOW_A * st.no) (TABLE_SIZE WINDOW_A * st.no) 0 st.aux
  pure { st with pre := pre, aux := aux }

def g_wnaf_n (chk : Bool) (bits : Int) : Option Sc → Option ((Nat → Int) × Int × (Nat → Int) × Int × Int)
  | some g => do
    let (ng_1, ng_128) ← split_128 chk g
    let (wg1, bg1) ← ecmult_wnaf chk (fun _ => 0) 129 ng_1 WINDOW_G
    let (wg128, bg128) ← ecmult_wnaf chk (fun _ => 0) 129 ng_128 WINDOW_G
    pure (wg1, bg1, wg128, bg128, max_bits (max_bits bits bg1) bg128)
  | none => pure ((fun _ => 0), 0, (fun _ => 0), 0, bits)

def strauss_wnaf_n (chk : Bool) (a : List Gej) (na : List Sc) (ng : Option Sc) : Option Gej := do
  let Z ← fe_set_int chk 1
  let st ← prep_loop chk a na a.length 0 ⟨0, Z, 0, [], [], []⟩
  let st ← tabs_n chk st
  let (wg1, bg1, wg128, bg128, bits) ← g_wnaf_n chk st.bits ng
  let r ← gej_set_infinity chk
  let r ← loop_n chk st wg1 wg128 bg1 bg128 bits.toNat r
  let inf ← gej_is_infinity chk r
  if inf == 0 then do
    let z ← fe_mul chk r.z st.Z
    pure { r with z := z }
  else pure r

def strauss_batch (chk : Bool) (inp_g_sc : Option Sc) (pts : List (Sc × Ge)) : Option Gej := do
  let r ← gej_set_infinity chk
  if inp_g_sc.isNone ∧ pts.length = 0 then pure r
  else do
    let points ← pts.mapM (fun p => gej_set_ge chk p.2)
    strauss_wnaf_n chk points (pts.map Prod.fst) inp_g_sc

end MagGen
