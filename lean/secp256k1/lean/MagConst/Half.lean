import MagConst.Impl
import Scalar.Split
import Scalar.ConstTimeSpec

namespace MagConst

open Field Modinv Scalar

def KV : Nat := 0xa4e88a7dcb13034ec2bdd6bf7c118d6b589ae84826ba29e4b5c2c1dcde9798d9

theorem sv_K : sval const_K = KV := by decide

theorem K_lt : KV < N := by decide

theorem K_def : KV = (2 ^ 129 - 1) * (1 + LAM) % N := by decide

theorem sv_off : sval S_OFFSET = 2 ^ 128 := by decide

end MagConst
