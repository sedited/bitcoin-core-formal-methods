import Group.Lambda

namespace Ecmult

open Spec

theorem nsmul_ne_zero (A : Pt 7) (hA : A ≠ 0) (k : ℕ) (h0 : 0 < k) (hk : k < n) : k • A ≠ 0 := by
  intro h
  have hd : addOrderOf A ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (SecpOrder.n_smul_eq_zero A)
  have ho : addOrderOf A = n := by
    rcases (Nat.dvd_prime n_prime).mp hd with e | e
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp e) hA
    · exact e
  have := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [ho] at this
  exact absurd (Nat.le_of_dvd h0 this) (by omega)

theorem zsmul_emod (P : Pt 7) (x : ℤ) : x • P = (x % (n : ℤ)) • P := by
  conv_lhs => rw [← Int.emod_add_mul_ediv x n]
  rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, SecpOrder.n_smul_eq_zero, zsmul_zero, add_zero]

theorem zsmul_congr (P : Pt 7) (x y : ℤ) (h : x % (n : ℤ) = y % (n : ℤ)) : x • P = y • P := by
  rw [zsmul_emod P x, zsmul_emod P y, h]

end Ecmult
