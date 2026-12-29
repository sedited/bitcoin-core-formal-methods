import MagGen.Impl
import MagGen.RngImpl

namespace MagGen

open Field Group Scalar

def bget (l : List UInt8) : Nat → UInt8 := fun i => l.getD i 0

def ecmult_gen_blind_full (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (seed : Option (List UInt8)) :
    Option GenCtx :=
  match seed with
  | none => ecmult_gen_blind chk prec ctx none
  | some s => do
    let kd ← get_b32 chk ctx.scalar_offset
    let (n1, n2) ← rng_nonces chk (kd ++ s)
    ecmult_gen_blind chk prec ctx (some (bget n1, bget n2))

def context_randomize (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (seed : Option (List UInt8)) :
    Option (Int × GenCtx) := do
  if ctx.built == 0 then none
  let ctx ← if ctx.built != 0 then ecmult_gen_blind_full chk prec ctx seed else pure ctx
  pure (1, ctx)

end MagGen
