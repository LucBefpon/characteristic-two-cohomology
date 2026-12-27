import CharTwo.SymbolCanonicalCochain

/-!
# The torsion and degree conditions under a graded algebra isomorphism

We preserve the actual homogeneous cochains. The irrelevant ideal is
carried onto the irrelevant ideal, so the same exponent tests torsion on
both sides, even for cochains with infinitely many arguments to check.
-/
namespace CharTwo.Canonical
noncomputable section
set_option autoImplicit false
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T]

structure GradingEquiv (U : IndexedAlgebra K R ℤ) (V : IndexedAlgebra K S ℤ) where
  e : R ≃ₐ[K] S
  mem : ∀ (i : ℤ) (x : R), e x ∈ V.space i ↔ x ∈ U.space i

namespace GradingEquiv
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K S ℤ} {W : IndexedAlgebra K T ℤ}
  (d : GradingEquiv U V)

def refl (U : IndexedAlgebra K R ℤ) : GradingEquiv U U := ⟨AlgEquiv.refl, fun _ _ => Iff.rfl⟩

def trans (f : GradingEquiv V W) : GradingEquiv U W :=
  ⟨d.e.trans f.e, fun i a => (f.mem i (d.e a)).trans (d.mem i a)⟩

def symm : GradingEquiv V U where
  e := d.e.symm
  mem i a := by rw [← d.mem, d.e.apply_symm_apply]

@[simp] theorem symm_symm : d.symm.symm = d := rfl

def pieceEquiv (i : ℤ) : U.space i ≃ₗ[K] V.space i where
  toFun x := ⟨d.e x.val, (d.mem i _).mpr x.property⟩
  invFun y := ⟨d.e.symm y.val, (d.symm.mem i _).mpr y.property⟩
  left_inv x := Subtype.ext (d.e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (d.e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add d.e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul d.e c x.val)

@[simp] theorem pieceEquiv_val (i : ℤ) (x : U.space i) :
    (d.pieceEquiv i x).val = d.e x.val := rfl

theorem irrelevant_le : Ideal.map d.e (irrelevant U) ≤ irrelevant V := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro x ⟨j,hj,hx⟩
  exact Ideal.subset_span (s := {a | ∃ j : ℤ, 0 < j ∧ a ∈ V.space j})
    ⟨j,hj,(d.mem j x).mpr hx⟩

theorem irrelevant_eq : Ideal.map d.e (irrelevant U) = irrelevant V := by
  refine le_antisymm d.irrelevant_le (fun a ha => ?_)
  have he : d.e.symm a ∈ irrelevant U := d.symm.irrelevant_le (Ideal.mem_map_of_mem _ ha)
  simpa only [AlgEquiv.apply_symm_apply] using Ideal.mem_map_of_mem d.e he

theorem torsion_map {n : ℕ} {x : I K R n} (hx : x ∈ torsion U n) :
    transport d.e n x ∈ torsion V n := by
  obtain ⟨m,hm⟩ := hx
  refine ⟨m, fun a ha => ?_⟩
  have hm' := Ideal.mem_map_of_mem d.symm.e ha
  rw [Ideal.map_pow, d.symm.irrelevant_eq] at hm'
  have he := congrArg (transport d.e n) (hm _ hm')
  rwa [transport_smul, show d.e (d.symm.e a) = a from d.e.apply_symm_apply a, map_zero] at he

theorem homogeneous_map {n : ℕ} {j : ℤ} {x : I K R n} (hx : x ∈ homogeneous U n j) :
    transport d.e n x ∈ homogeneous V n j := by
  induction n generalizing j with
  | zero => exact (d.mem j x).mpr hx
  | succ n ih =>
    intro i a ha
    rw [transport_at]
    exact ih ((homogeneous_succ U).mp hx i _ ((d.symm.mem i a).mpr ha))

theorem cycle_map {n : ℕ} {j : ℤ} {x : I K R (n+1)} (hx : x ∈ cycles U n j) :
    transport d.e (n+1) x ∈ cycles V n j := by
  refine (mem_cycles V).mpr ⟨⟨d.homogeneous_map hx.1.1, d.torsion_map hx.1.2⟩, ?_⟩
  rw [← transport_d, ((mem_cycles U).mp hx).2, map_zero]

theorem incoming_map {n : ℕ} {j : ℤ} {x : I K R n} (hx : x ∈ incoming U n j) :
    transport d.e n x ∈ incoming V n j := by
  cases n with
  | zero =>
    rw [incoming_zero, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  | succ n =>
    rw [incoming_succ] at hx ⊢
    exact ⟨d.homogeneous_map hx.1, d.torsion_map hx.2⟩

end GradingEquiv
end
end CharTwo.Canonical
