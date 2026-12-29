import MagGen.GenBlind
import MagGen.Rng
import MagGen.ImplRng

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult

theorem blind_full_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (h : GenInv ctx) (seed : Option (List UInt8))
    (hs : ∀ s, seed = some s → s.length = 32) :
    ∃ ctx', ecmult_gen_blind_full chk prec_gen ctx seed = some ctx' ∧ GenInv ctx' ∧ ctx'.built = ctx.built := by
  cases seed with
  | none => exact blind_none_spec chk ctx
  | some s =>
    obtain ⟨kd, ekd, lkd, -⟩ := get_b32_spec chk ctx.scalar_offset h.1
    obtain ⟨n1, n2, en⟩ := rng_nonces_ok chk (kd ++ s) (by rw [List.length_append, lkd, hs s rfl])
    obtain ⟨c, ec, hc, hb⟩ := blind_seed_spec chk h0 ctx h (bget n1) (bget n2)
    refine ⟨c, ?_, hc, hb⟩
    unfold ecmult_gen_blind_full
    dsimp only
    rw [ekd, rbind, en, rbind]
    exact ec

theorem context_randomize_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (h : GenInv ctx) (hb : ctx.built ≠ 0)
    (seed : Option (List UInt8)) (hs : ∀ s, seed = some s → s.length = 32) :
    ∃ ctx', context_randomize chk prec_gen ctx seed = some (1, ctx') ∧ GenInv ctx' := by
  obtain ⟨c, e, hc, -⟩ := blind_full_spec chk h0 ctx h seed hs
  refine ⟨c, ?_, hc⟩
  unfold context_randomize
  simp [hb, e]

theorem context_randomize_unbuilt (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (hb : ctx.built = 0)
    (seed : Option (List UInt8)) : context_randomize chk prec ctx seed = none := by
  unfold context_randomize
  simp [hb]

end MagGen
