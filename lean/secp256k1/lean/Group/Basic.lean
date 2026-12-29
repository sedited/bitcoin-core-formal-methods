import Group.Rep

namespace Group

open Field Spec Modinv

theorem ge_set_infinity_spec (chk : Bool) : ∃ r, ge_set_infinity chk = some r ∧ GeOK r ∧ r.infinity = 1 := by
  obtain ⟨z, hz, zv, -, zm, -⟩ := fe_set_int_F chk 0 (le_refl _) (by decide)
  simp only [ite_eq_left] at zm
  have hr : GeOK ⟨z, z, 1⟩ := ⟨zv, zv, by rw [zm]; decide, by rw [zm]; decide, Or.inr rfl⟩
  simp only [ge_set_infinity]
  rw [hz, obind, obind, ge_verify_ok chk _ hr, obind]
  exact ⟨_, rfl, hr, rfl⟩

theorem gej_set_infinity_spec (chk : Bool) :
    ∃ r, gej_set_infinity chk = some r ∧ GejOK r ∧ r.infinity = 1 ∧ toF r.x = 0 ∧ toF r.y = 0 ∧ toF r.z = 0 := by
  obtain ⟨z, hz, zv, -, zm, zf, -⟩ := fe_set_int_F chk 0 (le_refl _) (by decide)
  simp only [ite_eq_left] at zm
  have hr : GejOK ⟨z, z, z, 1⟩ := ⟨zv, zv, zv, by rw [zm]; decide, by rw [zm]; decide, by rw [zm]; decide, Or.inr rfl⟩
  have zf' : toF z = 0 := by rw [zf]; simp
  simp only [gej_set_infinity]
  rw [hz, obind, obind, obind, gej_verify_ok chk _ hr, obind]
  exact ⟨_, rfl, hr, rfl, zf', zf', zf'⟩

theorem ge_set_xy_spec (chk : Bool) (x y : Fe) (hx : Valid x) (hy : Valid y) (mx : x.magnitude ≤ 4)
    (my : y.magnitude ≤ 3) : ge_set_xy chk x y = some ⟨x, y, 0⟩ ∧ GeOK ⟨x, y, 0⟩ := by
  have hr : GeOK ⟨x, y, 0⟩ := ⟨hx, hy, mx, my, Or.inl rfl⟩
  simp only [ge_set_xy]
  rw [fe_verify_ok chk _ hx, obind, fe_verify_ok chk _ hy, obind, ge_verify_ok chk _ hr, obind]
  exact ⟨rfl, hr⟩

theorem ge_is_infinity_spec (chk : Bool) (a : Ge) (h : GeOK a) : ge_is_infinity chk a = some a.infinity := by
  simp only [ge_is_infinity]
  rw [ge_verify_ok chk _ h, obind]
  rfl

theorem gej_is_infinity_spec (chk : Bool) (a : Gej) (h : GejOK a) : gej_is_infinity chk a = some a.infinity := by
  simp only [gej_is_infinity]
  rw [gej_verify_ok chk _ h, obind]
  rfl

theorem ge_neg_spec (chk : Bool) (b : F) (a : Ge) (h : GeOK a) :
    ∃ r, ge_neg chk a = some r ∧ GeOK r ∧ r.infinity = a.infinity ∧ r.x = a.x ∧ toF r.y = -toF a.y ∧
      (∀ Z, GeOnZ b a Z → GeOnZ b r Z) ∧ (∀ Z, toPtZ b r Z = -toPtZ b a Z) ∧ (GeOn b a → GeOn b r) ∧
      toPt b r = -toPt b a := by
  obtain ⟨y1, e1, v1, m1, -, f1⟩ := fe_normalize_weak_F chk a.y h.y
  obtain ⟨y2, e2, v2, m2, -, f2⟩ := fe_negate_F chk y1 1 v1 (by decide) (by decide) (by rw [m1])
  have hr : GeOK ⟨a.x, y2, a.infinity⟩ := ⟨h.x, v2, h.mx, by rw [m2]; decide, h.inf⟩
  simp only [ge_neg]
  rw [ge_verify_ok chk _ h, obind, e1, obind, e2, obind, ge_verify_ok chk _ hr, obind]
  have fy : toF y2 = -toF a.y := by rw [f2, f1]
  refine ⟨_, rfl, hr, rfl, rfl, fy, ?_, ?_, ?_, ?_⟩
  · intro Z hZ hi
    obtain ⟨z0, hon⟩ := hZ hi
    refine ⟨z0, ?_⟩
    unfold OnJ at hon ⊢
    simp only [fy, neg_sq]
    exact hon
  · intro Z
    unfold toPtZ
    split
    · simp only [fy, ptJ_neg]
    · simp
  · intro hon hi
    have := hon hi
    unfold OnJ at this ⊢
    simp only [fy, neg_sq]
    exact this
  · unfold toPt
    split
    · simp only [fy, ptJ_neg]
    · simp

theorem gej_neg_spec (chk : Bool) (b : F) (a : Gej) (h : GejOK a) :
    ∃ r, gej_neg chk a = some r ∧ GejOK r ∧ r.infinity = a.infinity ∧ r.x = a.x ∧ r.z = a.z ∧
      toF r.y = -toF a.y ∧ (JOn b a → JOn b r) ∧ toPtJ b r = -toPtJ b a := by
  obtain ⟨y1, e1, v1, m1, -, f1⟩ := fe_normalize_weak_F chk a.y h.y
  obtain ⟨y2, e2, v2, m2, -, f2⟩ := fe_negate_F chk y1 1 v1 (by decide) (by decide) (by rw [m1])
  have hr : GejOK ⟨a.x, y2, a.z, a.infinity⟩ := ⟨h.x, v2, h.z, h.mx, by rw [m2]; decide, h.mz, h.inf⟩
  simp only [gej_neg]
  rw [gej_verify_ok chk _ h, obind, e1, obind, e2, obind, gej_verify_ok chk _ hr, obind]
  have fy : toF y2 = -toF a.y := by rw [f2, f1]
  refine ⟨_, rfl, hr, rfl, rfl, rfl, fy, ?_, ?_⟩
  · intro hon hi
    obtain ⟨z0, o⟩ := hon hi
    refine ⟨z0, ?_⟩
    unfold OnJ at o ⊢
    simp only [fy, neg_sq]
    exact o
  · unfold toPtJ
    split
    · simp only [fy, ptJ_neg]
    · simp

theorem gej_set_ge_spec (chk : Bool) (b : F) (a : Ge) (h : GeOK a) :
    ∃ r, gej_set_ge chk a = some r ∧ GejOK r ∧ r.infinity = a.infinity ∧ r.x = a.x ∧ r.y = a.y ∧ toF r.z = 1 ∧
      (GeOn b a → JOn b r) ∧ toPtJ b r = toPt b a := by
  obtain ⟨z, hz, zv, -, zm, zf, -⟩ := fe_set_int_F chk 1 (by decide) (by decide)
  simp only [show ((1 : Int) = 0) = False by decide, ite_false] at zm
  have hr : GejOK ⟨a.x, a.y, z, a.infinity⟩ :=
    ⟨h.x, h.y, zv, h.mx, le_trans h.my (by decide), by rw [zm], h.inf⟩
  have zf' : toF z = 1 := by rw [zf]; simp
  simp only [gej_set_ge]
  rw [ge_verify_ok chk _ h, obind, hz, obind, gej_verify_ok chk _ hr, obind]
  refine ⟨_, rfl, hr, rfl, rfl, rfl, zf', ?_, ?_⟩
  · intro hon hi
    exact ⟨by simp only [zf']; exact one_ne_zero, by simp only [zf']; exact hon hi⟩
  · unfold toPtJ toPt
    simp only [zf']

theorem ge_to_storage_spec (chk : Bool) (a : Ge) (h : GeOK a) (hi : a.infinity = 0) :
    ∃ s, ge_to_storage chk a = some s ∧ stv s.x = (toF a.x).val ∧ stv s.y = (toF a.y).val := by
  obtain ⟨x1, e1, v1, -, n1, f1, -⟩ := fe_normalize_F chk a.x h.x
  obtain ⟨y1, e2, v2, -, n2, f2, -⟩ := fe_normalize_F chk a.y h.y
  obtain ⟨sx, e3, s3⟩ := fe_to_storage_F chk x1 v1 n1
  obtain ⟨sy, e4, s4⟩ := fe_to_storage_F chk y1 v2 n2
  simp only [ge_to_storage]
  rw [ge_verify_ok chk _ h, obind, vbind _ (by simp [hi]), e1, obind, e2, obind, e3, obind, e4, obind]
  exact ⟨_, rfl, by rw [s3, f1], by rw [s4, f2]⟩

theorem ge_from_storage_spec (chk : Bool) (s : GeSt) (hx : stv s.x < Field.P) (hy : stv s.y < Field.P) :
    ∃ r, ge_from_storage chk s = some r ∧ GeOK r ∧ r.infinity = 0 ∧ r.x.normalized = 1 ∧ r.y.normalized = 1 ∧
      (toF r.x).val = stv s.x ∧ (toF r.y).val = stv s.y := by
  obtain ⟨x1, e1, v1, m1, n1, -, f1⟩ := fe_from_storage_F chk s.x hx
  obtain ⟨y1, e2, v2, m2, n2, -, f2⟩ := fe_from_storage_F chk s.y hy
  have hr : GeOK ⟨x1, y1, 0⟩ := ⟨v1, v2, by rw [m1]; decide, by rw [m2]; decide, Or.inl rfl⟩
  simp only [ge_from_storage]
  rw [e1, obind, e2, obind, ge_verify_ok chk _ hr, obind]
  exact ⟨_, rfl, hr, rfl, n1, n2, f1, f2⟩

end Group
