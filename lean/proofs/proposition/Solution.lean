import Target

namespace CyclicNine

private def u : FreeGroup Bool := FreeGroup.of false
private def y : FreeGroup Bool := FreeGroup.of true
private def word (g : ZMod 9) : FreeGroup Bool := u ^ g.val
private def inH (g : ZMod 9) : Prop := ∃ h : ZMod 9, g = 3 * h

private theorem inH_iff (g : ZMod 9) : inH g ↔ g = 0 ∨ g = 3 ∨ g = 6 :=
  show ∀ g : ZMod 9, (∃ h : ZMod 9, g = 3 * h) ↔ (g = 0 ∨ g = 3 ∨ g = 6) by decide
  |> fun h => h g

private theorem zero_or_three_or_six :
    ∀ g : ZMod 9, 3 * g = 0 → g = 0 ∨ g = 3 ∨ g = 6 := by decide

private def relations (κ : ZMod 9 ≃ ZMod 9) : Set (FreeGroup Bool) :=
  { r | r = u ^ (9 : ℕ) ∨
    (∃ h : ZMod 9, inH h ∧ r = y * word h * y⁻¹ * (word (κ h))⁻¹) ∨
    (∃ t : Fin 3,
      r = (word ((t.val : ZMod 9) - κ (t.val : ZMod 9)) * y) ^ (3 : ℕ)) }

private theorem preservesH (κ : ZMod 9 ≃ ZMod 9)
    (addH : ∀ h g, inH h → κ (h + g) = κ h + κ g) :
    κ 0 = 0 ∧ κ 6 = κ 3 + κ 3 ∧ (κ 3 = 3 ∨ κ 3 = 6) := by
  have h0 : κ 0 = 0 := by
    have h := addH 0 0 ((inH_iff 0).mpr (Or.inl rfl))
    have eq : 0 + κ 0 = κ 0 + κ 0 := by simpa only [zero_add] using h
    exact (add_right_cancel eq).symm
  have threeH : inH 3 := (inH_iff 3).mpr (Or.inr (Or.inl rfl))
  have h6 : κ 6 = κ 3 + κ 3 := addH 3 3 threeH
  have h36 : κ 0 = κ 3 + κ 6 := addH 3 6 threeH
  have cube : 3 * κ 3 = 0 := by
    rw [h0, h6] at h36
    calc
      3 * κ 3 = κ 3 + (κ 3 + κ 3) := by ring
      _ = 0 := h36.symm
  refine ⟨h0, h6, ?_⟩
  rcases zero_or_three_or_six _ cube with bad | h
  · have eq : κ 3 = κ 0 := bad.trans h0.symm
    exact False.elim ((by decide : (3 : ZMod 9) ≠ 0) (κ.injective eq))
  · exact h

private def evaluate {G : Type*} [Group G] (U Y : G) : FreeGroup Bool →* G :=
  FreeGroup.lift (fun b => if b then Y else U)

@[simp] private theorem evaluate_u {G : Type*} [Group G] (U Y : G) :
    evaluate U Y u = U := by simp [evaluate, u, FreeGroup.lift_apply_of]

@[simp] private theorem evaluate_y {G : Type*} [Group G] (U Y : G) :
    evaluate U Y y = Y := by simp [evaluate, y, FreeGroup.lift_apply_of]

private theorem model {G : Type*} [Group G] (κ : ZMod 9 ≃ ZMod 9) (U Y : G)
    (order : U ^ 9 = 1)
    (onH : ∀ h, inH h → Y * U ^ h.val * Y⁻¹ = U ^ (κ h).val)
    (cubes : ∀ d : ℕ, (U ^ d * Y) ^ 3 = 1) :
    ∀ g : ZMod 9, word g ∈ Subgroup.normalClosure (relations κ) → U ^ g.val = 1 := by
  have kills : Subgroup.normalClosure (relations κ) ≤ (evaluate U Y).ker := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    change r = u ^ (9 : ℕ) ∨
      (∃ h : ZMod 9, inH h ∧ r = y * word h * y⁻¹ * (word (κ h))⁻¹) ∨
      (∃ t : Fin 3,
        r = (word ((t.val : ZMod 9) - κ (t.val : ZMod 9)) * y) ^ (3 : ℕ)) at hr
    change evaluate U Y r = 1
    rcases hr with rfl | ⟨h, hh, rfl⟩ | ⟨t, rfl⟩
    · simpa using order
    · simp [word, onH h hh]
    · simpa [word] using cubes ((t.val : ZMod 9) - κ (t.val : ZMod 9)).val
  intro g hg
  simpa [word, MonoidHom.mem_ker] using kills hg

private abbrev Plane := ZMod 9 × ZMod 9

/-- Translation by a vector of order nine. Its triple is fixed by the rotation. -/
private def shift : Equiv.Perm Plane where
  toFun p := (p.1 + 1, p.2 - 1)
  invFun p := (p.1 - 1, p.2 + 1)
  left_inv p := by simp
  right_inv p := by simp

/-- The order-three linear map with vanishing sum of its three powers. -/
private def spin : Equiv.Perm Plane where
  toFun p := (-p.2, p.1 - p.2)
  invFun p := (p.2 - p.1, -p.1)
  left_inv p := by apply Prod.ext <;> simp
  right_inv p := by apply Prod.ext <;> simp

private theorem shift_pow (d : ℕ) (p : Plane) :
    (shift ^ d) p = (p.1 + (d : ZMod 9), p.2 - (d : ZMod 9)) := by
  induction d generalizing p with
  | zero => simp [Equiv.Perm.one_apply]
  | succ d ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    apply Prod.ext <;> simp [shift, Nat.cast_succ] <;> ring

private theorem shift_nine : shift ^ 9 = 1 := by
  apply Equiv.Perm.ext
  intro p
  simp [shift_pow, Equiv.Perm.one_apply, show (9 : ZMod 9) = 0 by decide]

private theorem shift_detects (g : ZMod 9) (h : shift ^ g.val = 1) : g = 0 := by
  have hp := congrArg (fun s : Equiv.Perm Plane => (s (0, 0)).1) h
  simpa [shift_pow, Equiv.Perm.one_apply] using hp

private theorem spin_cubes (d : ℕ) : (shift ^ d * spin) ^ 3 = 1 := by
  apply Equiv.Perm.ext
  intro p
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
  simp only [Equiv.Perm.mul_apply, shift_pow, Equiv.Perm.one_apply, spin,
    Equiv.coe_fn_mk]
  apply Prod.ext <;> dsimp <;> ring

private theorem spin_commutes_three : Commute spin (shift ^ 3) := by
  apply Equiv.Perm.ext
  intro p
  simp only [Equiv.Perm.mul_apply, shift_pow, spin, Equiv.coe_fn_mk]
  apply Prod.ext <;> dsimp <;> ring_nf
  rw [show (6 : ZMod 9) = -3 by decide]

private theorem affine_model (κ : ZMod 9 ≃ ZMod 9)
    (h0 : κ 0 = 0) (h3 : κ 3 = 3) (h6 : κ 6 = κ 3 + κ 3)
    (g : ZMod 9) (hg : word g ∈ Subgroup.normalClosure (relations κ)) : g = 0 := by
  apply shift_detects
  apply model κ shift spin shift_nine _ spin_cubes g hg
  intro h hh
  have fixes : κ h = h := by
    rcases (inH_iff h).mp hh with rfl | rfl | rfl
    · exact h0
    · exact h3
    · rw [h6, h3]
      decide
  rw [fixes, mul_inv_eq_iff_eq_mul]
  rcases (inH_iff h).mp hh with rfl | rfl | rfl
  · change spin * shift ^ (0 : ℕ) = shift ^ (0 : ℕ) * spin
    simp
  · rw [show (3 : ZMod 9).val = 3 by decide]
    exact spin_commutes_three.eq
  · rw [show (6 : ZMod 9).val = 3 * 2 by decide, pow_mul]
    exact (spin_commutes_three.pow_right 2).eq

private abbrev residueGen : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

private theorem residue_power (d : ℕ) :
    residueGen ^ d = Multiplicative.ofAdd (d : ZMod 3) := by
  change Multiplicative.ofAdd (d • (1 : ZMod 3)) = _
  simp [nsmul_eq_mul]

private theorem residue_model (κ : ZMod 9 ≃ ZMod 9)
    (h0 : κ 0 = 0) (h3 : κ 3 = 6) (h6 : κ 6 = κ 3 + κ 3)
    (g : ZMod 9) (hg : word g ∈ Subgroup.normalClosure (relations κ)) : inH g := by
  have hgen : residueGen ^ 3 = 1 := by decide
  have kills := model κ residueGen 1 (by decide) (by
    intro h hh
    rcases (inH_iff h).mp hh with rfl | rfl | rfl
    · simp [h0]
    · rw [h3]
      decide
    · rw [h6, h3]
      decide) (by
    intro d
    rw [mul_one, ← pow_mul, Nat.mul_comm, pow_mul, hgen, one_pow]) g hg
  rw [residue_power] at kills
  change (g.val : ZMod 3) = 0 at kills
  have h : ∀ x : ZMod 9, (x.val : ZMod 3) = 0 → x = 0 ∨ x = 3 ∨ x = 6 := by decide
  exact (inH_iff g).mpr (h g kills)

/-- An element of order dividing three cannot be nontrivially inverted by an
element whose order also divides three. -/
private theorem collapse_of_inverting {G : Type*} [Group G] (A Y : G)
    (a3 : A ^ 3 = 1) (y3 : Y ^ 3 = 1)
    (conj : Y * A * Y⁻¹ = A ^ 2) : A = 1 := by
  have inv : A ^ 2 = A⁻¹ := by
    have h : A ^ 2 * A = 1 := by simpa only [pow_succ] using a3
    simpa only [one_mul] using (eq_mul_inv_of_mul_eq h)
  have h : Y * A * Y⁻¹ = A⁻¹ := conj.trans inv
  have h' : Y * A⁻¹ * Y⁻¹ = A := by
    have hi := congrArg (fun a : G => a⁻¹) h
    simpa [mul_assoc] using hi
  have h2 : Y * (Y * A * Y⁻¹) * Y⁻¹ = A := by rw [h, h']
  have e : A = A⁻¹ := calc
    A = Y ^ 3 * A * (Y ^ 3)⁻¹ := by rw [y3]; simp
    _ = Y * (Y * (Y * A * Y⁻¹) * Y⁻¹) * Y⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]; group
    _ = A⁻¹ := by rw [h2, h]
  have a2 : A ^ 2 = 1 := by
    calc
      A ^ 2 = A * A := pow_two A
      _ = A⁻¹ * A := congrArg (· * A) e
      _ = 1 := inv_mul_cancel A
  simpa [pow_succ, a2] using a3

private theorem killed_H (κ : ZMod 9 ≃ ZMod 9) (h0 : κ 0 = 0) (h3 : κ 3 = 6)
    (g : ZMod 9) (hg : inH g) : word g ∈ Subgroup.normalClosure (relations κ) := by
  let π := PresentedGroup.mk (relations κ)
  let U := π u
  let Y := π y
  have u9 : U ^ 9 = 1 := by
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (show u ^ (9 : ℕ) ∈ relations κ from Or.inl rfl)
  have y3 : Y ^ 3 = 1 := by
    have h := PresentedGroup.one_of_mem (show
      (word ((0 : ℕ) - κ 0) * y) ^ 3 ∈ relations κ from
        Or.inr (Or.inr ⟨0, rfl⟩))
    simpa [word, h0, π, Y] using h
  have conj : Y * U ^ 3 * Y⁻¹ = (U ^ 3) ^ 2 := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (show
        y * word 3 * y⁻¹ * (word (κ 3))⁻¹ ∈ relations κ from
          Or.inr (Or.inl ⟨3, (inH_iff 3).mpr (Or.inr (Or.inl rfl)), rfl⟩))
    simpa [π, U, Y, word, h3, ← pow_mul, show (3 : ZMod 9).val = 3 by decide,
      show (6 : ZMod 9).val = 6 by decide] using h
  have u3 : U ^ 3 = 1 :=
    collapse_of_inverting (U ^ 3) Y (by rw [← pow_mul]; exact u9) y3 conj
  apply PresentedGroup.mk_eq_one_iff.mp
  change π (u ^ g.val) = 1
  rw [map_pow]
  change U ^ g.val = 1
  rcases (inH_iff g).mp hg with rfl | rfl | rfl
  · simp
  · exact u3
  · change U ^ (3 * 2) = 1
    rw [pow_mul, u3, one_pow]

theorem kernel_classification : wishpool_target_prop := by
  change ∀ κ : ZMod 9 ≃ ZMod 9,
    (∀ h g, inH h → κ (h + g) = κ h + κ g) → _ → _ →
      ∀ g, word g ∈ Subgroup.normalClosure (relations κ) ↔
        g = 0 ∨ (κ 3 = 6 ∧ inH g)
  intro κ addH _ _ g
  obtain ⟨h0, h6, h3 | h3⟩ := preservesH κ addH
  · constructor
    · intro hg
      exact Or.inl (affine_model κ h0 h3 h6 g hg)
    · rintro (rfl | ⟨bad, _⟩)
      · simp [word]
      · exact False.elim ((by decide : (3 : ZMod 9) ≠ 6) (h3.symm.trans bad))
  · constructor
    · intro hg
      exact Or.inr ⟨h3, residue_model κ h0 h3 h6 g hg⟩
    · rintro (rfl | ⟨_, hg⟩)
      · simp [word]
      · exact killed_H κ h0 h3 g hg

end CyclicNine

theorem wishpool_solution : wishpool_target_prop := by
  exact CyclicNine.kernel_classification
