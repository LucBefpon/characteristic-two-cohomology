import MarkBridgeInterval

/-!
# Equations of the closed marked product inside the ambient completion

The actual vertical maps are quotients. The kernel on the ambient series
consists precisely of series whose coefficients are approximable, to
every finite order, by the original residual equations. No hypothesis
of surjectivity on completions or of exactness of an inverse limit is used.
-/
namespace MarkBridge
noncomputable section
open PhaseTwo.Multiplicity PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open SchemeMarked
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T}
    {u : A →ₐ[K] K} {x : B →ₐ[K] K} {w : S →ₐ[K] K} {y : T →ₐ[K] K}
    {n : ℕ}

private theorem lift_power (hp : Function.Surjective p) (hu : x.comp p = u)
    (t : ℕ) {b : B} (hb : b ∈ (RingHom.ker x)^t) :
    ∃ a ∈ (RingHom.ker u)^t, p a = b := by
  have eq : Ideal.map p (RingHom.ker u) = RingHom.ker x := by
    subst u
    ext c
    rw [Ideal.mem_map_iff_of_surjective _ hp]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    intro hc
    obtain ⟨a, rfl⟩ := hp c
    exact ⟨a, hc, rfl⟩
  have he : b ∈ Ideal.map p ((RingHom.ker u)^t) := by
    rw [Ideal.map_pow, eq]
    exact hb
  exact (Ideal.mem_map_iff_of_surjective _ hp).mp he

/-- Lift a compatible family one order at a time. The correction in the
(t+1)-st power preserves the lift already chosen at order t. -/
theorem pull_surjective (hp : Function.Surjective p) (hu : x.comp p = u) :
    Function.Surjective (Formal.pull hu) := by
  intro b
  let X (t : ℕ) := {a : A // jet x t (p a) = b.val t}
  obtain ⟨a₀, ha₀⟩ := hp (Formal.reprAt b 0)
  have h₀ : jet x 0 (p a₀) = b.val 0 := by rw [ha₀, Formal.reprAt_jet]
  have step (t : ℕ) (a : X t) : ∃ c : X (t+1), jet u t c.val = jet u t a.val := by
    have hd : jet x t (Formal.reprAt b (t+1)) = jet x t (p a.val) :=
      (Formal.restrict_repr (Formal.reprAt_jet b (t+1)) (Nat.le_succ t)).trans a.property.symm
    obtain ⟨e, he, he'⟩ := lift_power hp hu _ ((jet_eq _ _ _ _).mp hd)
    refine ⟨⟨e + a.val, ?_⟩, ?_⟩
    · rw [map_add p, he', sub_add_cancel, Formal.reprAt_jet]
    · change jet u t (e + a.val) = _
      rw [map_add, (jet_eq_zero _ _ _).mpr he, zero_add]
  let s : ∀ t, X t := Nat.rec (motive := X) ⟨a₀, h₀⟩ (fun t a => (step t a).choose)
  have agree (m r : ℕ) (le : m ≤ r) : jet u m (s r).val = jet u m (s m).val := by
    induction r, le using Nat.le_induction with
    | base => rfl
    | succ r h ih => exact (congrArg (cut u h) (step r (s r)).choose_spec).trans ih
  refine ⟨⟨fun t => jet u t (s t).val, ?_⟩, Subtype.ext (funext fun t => (s t).property)⟩
  intro m r h
  exact agree m r h

theorem pull_kernel (hp : Function.Surjective p) (hu : x.comp p = u) (b : completion u) :
    b ∈ RingHom.ker (Formal.pull hu) ↔
      ∀ t, ∃ a : A, p a = 0 ∧ jet u t a = projectJet u t b := by
  rw [RingHom.mem_ker]
  constructor
  · intro h t
    obtain ⟨a, ha⟩ := jet_surj u t (projectJet u t b)
    have e := congrArg (projectJet x t) h
    rw [Formal.pull_project, ← ha, Formal.jets_apply, map_zero] at e
    obtain ⟨c, hc, hc'⟩ := lift_power hp hu _ ((jet_eq_zero _ _ _).mp e)
    refine ⟨a - c, ?_, ?_⟩
    · rw [map_sub, hc', sub_self]
    · rw [map_sub, (jet_eq_zero _ _ _).mpr hc, sub_zero, ha]
  intro h
  apply Formal.ext_jet
  intro t
  obtain ⟨a, ha, e⟩ := h t
  rw [Formal.pull_project, ← e, Formal.jets_apply, ha, map_zero, map_zero]

theorem completedMap_surjective (hp : Function.Surjective p) (hu : x.comp p = u) :
    Function.Surjective (completedMap hu) :=
  pull_surjective (germ_surjective hp hu) (Formal.local_point hu)

/-- Use equations in the original affine ring even though b belongs
to the completion of the actual local ring. -/
theorem completedMap_kernel (hp : Function.Surjective p) (hu : x.comp p = u) (b : Completed u) :
    b ∈ RingHom.ker (completedMap hu) ↔
      ∀ t, ∃ a : A, p a = 0 ∧ jet u t a = projectJet u t ((Formal.localIso u).symm b) := by
  rw [← pull_kernel hp hu, RingHom.mem_ker, RingHom.mem_ker, ← inverse_local_natural,
    map_eq_zero_iff _ (Formal.localIso x).symm.injective]

namespace Comparison
variable (L : Comparison p q x y u w n)

include L in
theorem residualOnto : Function.Surjective q := by
  intro b
  obtain ⟨f, hf⟩ := L.polyOnto (MvPolynomial.C b)
  refine ⟨f.coeff 0, ?_⟩
  have he := congrArg (fun g : MvPolynomial (Fin n) T => g.coeff 0) hf
  rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map, MvPolynomial.coeff_C, ite_eq_left rfl] at he
  exact he

/-- The closed completion as the literal quotient, with the comparison
on every class prescribed by the original ambient chart. -/
theorem quotientProducts :
    ∃ E : (Completed u ⧸ RingHom.ker (completedMap L.left)) ≃ₐ[K]
        MvPowerSeries (Fin n) (Completed y),
      ∀ b d, MvPowerSeries.coeff d (E (Ideal.Quotient.mk _ b)) =
        completedMap L.right (MvPowerSeries.coeff d (productIso L.ambient.arrow b)) := by
  let E := Ideal.quotientKerAlgEquivOfSurjective (completedMap_surjective L.onto L.left)
  refine ⟨E.trans (productIso L.closed.arrow), fun b d => ?_⟩
  exact product_coeff L.left L.right L.germs.square b d

theorem residual_equations (b : Completed u) :
    b ∈ RingHom.ker (completedMap L.left) ↔
      ∀ (d : Fin n →₀ ℕ) (t : ℕ), ∃ a : S, q a = 0 ∧
        jet w t a = projectJet w t ((Formal.localIso w).symm
          (MvPowerSeries.coeff d (productIso L.ambient.arrow b))) := by
  rw [L.kernel]
  exact forall_congr' fun _ => completedMap_kernel L.residualOnto L.right _

end Comparison
end
end MarkBridge

#print axioms MarkBridge.pull_surjective
#print axioms MarkBridge.pull_kernel
#print axioms MarkBridge.completedMap_surjective
#print axioms MarkBridge.completedMap_kernel
#print axioms MarkBridge.Comparison.residualOnto
#print axioms MarkBridge.Comparison.quotientProducts
#print axioms MarkBridge.Comparison.residual_equations
