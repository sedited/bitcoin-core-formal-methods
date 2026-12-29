import BlockBounds
import SerCompose

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--emit-bounds"] =>
    IO.println BlockBounds.emitCoupledBoundsJson
    return 0
  | _ =>
    IO.eprintln "usage: scriptlink --emit-bounds"
    return 2
