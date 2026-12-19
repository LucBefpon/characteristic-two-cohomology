import CharTwo.VertexDualityTrace

/-!
# Homogeneous projections on ordinary Hom

The source and target are graded over P. Test on pure source elements
and project the corresponding values using the coinduced projections.
This works without a finite-support hypothesis on injective terms.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}
    [Algebra K T] [IsScalarTower K P T]
    {U : IndexedAlgebra K P ℤ} {V : IndexedAlgebra K T ℤ}
    (L : Internal U) (M : Internal V)

def Over (U : IndexedAlgebra K P ℤ) (V : IndexedAlgebra K T ℤ) : Prop :=
  ∀ {i : ℤ} {a : P}, a ∈ U.space i → algebraMap P T a ∈ V.space i

def HasDegree (U : IndexedAlgebra K P ℤ) (V : IndexedAlgebra K T ℤ) (j : ℤ)
    (f : Hom K P T n) : Prop :=
  ∀ (i : ℤ) (t : T), t ∈ V.space i → f t ∈ homogeneous U n (i+j)

def average (j : ℤ) (f : Hom K P T n) : T →ₗ[K] I K P n :=
  M.assemble fun i => (Direct.project L n (i+j)).comp ((f.restrictScalars K).comp (V.space i).subtype)

theorem average_apply (j : ℤ) (f : Hom K P T n) {l : ℤ} {t : T} (ht : t ∈ V.space l) :
    average L M j f t = Direct.project L n (l+j) (f t) :=
  M.assemble_apply (fun a =>
    (Direct.project L n (a+j)).comp ((f.restrictScalars K).comp (V.space a).subtype)) ⟨t,ht⟩

variable (H : Over U V)

include H in
theorem average_smul (j : ℤ) (f : Hom K P T n) (a : P) (x : T) :
    average L M j f (a • x) = a • average L M j f x := by
  obtain ⟨s,hs⟩ := L.decompose a
  obtain ⟨t,ht⟩ := M.decompose x
  rw [←hs,←ht,Finset.sum_smul,Finset.sum_smul,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.smul_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hg : L.proj l a • M.proj k x ∈ V.space (l+k) := by
    rw [Algebra.smul_def]
    exact V.mul (H (L.homogeneous l a)) (M.homogeneous k x)
  rw [average_apply L M _ _ hg,average_apply L M _ _ (M.homogeneous k x),map_smul,
    add_assoc,Direct.project_smul L (L.homogeneous l a)]

def project (j : ℤ) (f : Hom K P T n) : Hom K P T n where
  toFun := average L M j f
  map_add' := map_add _
  map_smul' := average_smul L M H j f

theorem project_apply (j : ℤ) (f : Hom K P T n) {l : ℤ} {t : T} (ht : t ∈ V.space l) :
    project L M H j f t = Direct.project L n (l+j) (f t) := average_apply L M j f ht

theorem project_degree (j : ℤ) (f : Hom K P T n) : HasDegree U V j (project L M H j f) := by
  intro l t ht
  rw [project_apply L M H _ _ ht]
  exact Direct.project_mem L _ _

omit [IsScalarTower K P T] in
include M in
theorem by_degree {f g : Hom K P T n}
    (e : ∀ (l : ℤ) (t : T), t ∈ V.space l → f t = g t) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨s,hs⟩ := M.decompose x
  rw [←hs,map_sum,map_sum]
  exact Finset.sum_congr rfl fun l _ => e l _ (M.homogeneous l _)

theorem project_zero (j : ℤ) : project L M H j (0 : Hom K P T n) = 0 := by
  apply by_degree M
  intro l t ht
  rw [project_apply L M H _ _ ht,LinearMap.zero_apply,map_zero]

theorem project_pure {j : ℤ} {f : Hom K P T n} (hf : HasDegree U V j f) (k : ℤ) :
    project L M H k f = if k = j then f else 0 := by
  apply by_degree M
  intro l t ht
  rw [project_apply L M H _ _ ht,Direct.project_pure L (hf l t ht)]
  simp only [add_right_inj]
  split <;> rfl

theorem project_d (j : ℤ) (f : Hom K P T n) :
    project L M H j (homD K P T n f) = homD K P T n (project L M H j f) := by
  apply by_degree M
  intro l t ht
  rw [project_apply L M H _ _ ht]
  exact (Direct.project_d L _ (f t)).trans
    (congrArg (differential K P n) (project_apply L M H j f ht).symm)

end
end CharTwo.Canonical.Ambient
