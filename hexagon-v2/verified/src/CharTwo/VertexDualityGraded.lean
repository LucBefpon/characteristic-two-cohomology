import CharTwo.VertexDualityDegree

/-!
# Quotient by genuinely homogeneous coboundaries

The classes called `degree` are also the cohomology of the degree-j
Hom complex itself. The proof projects a possibly inhomogeneous
primitive. The augmented degree-zero term contributes no boundaries.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P R : Type} [Field K] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R]
    (U : IndexedAlgebra K P ℤ) (W : IndexedAlgebra K R ℤ) (n : ℕ) (j : ℤ)

def gradedCycles : Submodule K (extCycles K P R n) where
  carrier := {z | HasDegree U W j z.val}
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' := fun hx hy i a ha => Submodule.add_mem _ (hx i a ha) (hy i a ha)
  smul_mem' := fun c _ hx i a ha => Submodule.smul_mem _ c (hx i a ha)

def forgetDegree : gradedCycles U W n j →ₗ[K] degree U W n j where
  toFun z := ⟨cls K P R n z.val,z.val,z.property,rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forgetDegree_onto : Function.Surjective (forgetDegree U W n j) := by
  intro x
  obtain ⟨z,hz,he⟩ := x.property
  exact ⟨⟨z,hz⟩,Subtype.ext he⟩

variable {U W} [IsScalarTower K P R] (L : Internal U) (N : Internal W) (H : Over U W)

include L N H in
theorem graded_boundaries (z : gradedCycles U W n j) :
    z ∈ LinearMap.ker (forgetDegree U W n j) ↔
      ∃ b : Hom K P R n, (n = 0 → b = 0) ∧ HasDegree U W j b ∧ homD K P R n b = z.val.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    have he : cls K P R n z.val = 0 := congrArg Subtype.val hx
    obtain ⟨b,hb,_,he'⟩ := (mem_boundary z.val).mp ((Submodule.Quotient.mk_eq_zero _).mp he)
    refine ⟨project L N H j b,fun h => by rw [hb h,project_zero],project_degree L N H j b,?_⟩
    rw [←project_d,he',project_pure L N H z.property,ite_eq_left rfl]
  rintro ⟨b,hb,_,he⟩
  exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr
    ((mem_boundary z.val).mpr ⟨b,hb,by simp [Kills],he⟩))

omit [IsScalarTower K P R] in
theorem graded_quotient (z y : gradedCycles U W n j) :
    forgetDegree U W n j z = forgetDegree U W n j y ↔
      z-y ∈ LinearMap.ker (forgetDegree U W n j) := by
  rw [LinearMap.mem_ker,Subtype.ext_iff,Subtype.ext_iff]
  change cls K P R n z.val = cls K P R n y.val ↔ cls K P R n (z.val-y.val) = 0
  rw [map_sub,sub_eq_zero]

include L N H in
theorem graded_quotient_iff (z y : gradedCycles U W n j) :
    forgetDegree U W n j z = forgetDegree U W n j y ↔
      ∃ b : Hom K P R n, (n = 0 → b = 0) ∧ HasDegree U W j b ∧
        homD K P R n b = z.val.val-y.val.val := by
  rw [graded_quotient,graded_boundaries n j L N H]
  rfl

variable {E : Type} [AddCommGroup E] [Module K E]

include L N H in
theorem graded_universal (f : gradedCycles U W n j →ₗ[K] E)
    (hf : ∀ (z : gradedCycles U W n j) (b : Hom K P R n), (n = 0 → b = 0) →
      HasDegree U W j b → homD K P R n b = z.val.val → f z = 0) :
    ∃! v : degree U W n j →ₗ[K] E, ∀ z, v (forgetDegree U W n j z) = f z := by
  let π := forgetDegree U W n j
  choose p hp using forgetDegree_onto U W n j
  have he (z y : gradedCycles U W n j) (h : π z = π y) : f z = f y := by
    obtain ⟨b,hb,hb',e⟩ := (graded_quotient_iff n j L N H z y).mp h
    have hz := hf (z-y) b hb hb' e
    have hs : f (z-y) = f z - f y := by
      apply (eq_sub_iff_add_eq).mpr
      rw [←map_add]
      exact congrArg f (sub_add_cancel z y)
    exact sub_eq_zero.mp (hs.symm.trans hz)
  let v : degree U W n j →ₗ[K] E :=
    { toFun := fun x => f (p x)
      map_add' := fun x y => (he _ (p x+p y) (by
        change π (p (x+y)) = π (p x + p y)
        rw [map_add]
        exact (hp _).trans (congrArg₂ (· + ·) (hp x).symm (hp y).symm))).trans (map_add f _ _)
      map_smul' := fun c x => (he _ (c • p x) (by
        change π (p (c • x)) = π (c • p x)
        rw [map_smul]
        exact (hp _).trans (congrArg (c • ·) (hp x).symm))).trans (map_smul f _ _) }
  have hv (z : gradedCycles U W n j) : v (π z) = f z := he _ z (hp _)
  refine ⟨v,hv,fun t ht => LinearMap.ext fun x => ?_⟩
  obtain ⟨z,rfl⟩ := forgetDegree_onto U W n j x
  exact (ht z).trans (hv z).symm

end
end CharTwo.Canonical.Ambient
