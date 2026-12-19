import CharTwo.SymbolCanonicalSections

/-!
# The canonical module as an ordinary module over the graded ring

The action on the finite sum is uniquely specified by the dual of
multiplication on local cohomology. We realize it by the generator
equivalence, verify its components and prove independence of that choice.
-/
namespace CharTwo.Canonical
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {U : IndexedAlgebra K R ℤ} {D : ℕ} {p : ℤ}

def sectionScale (M : Module R (sections U D)) (a : R) (z : sections U D) : sections U D :=
  letI := M
  a • z

def SectionMultiplication (M : Module R (sections U D)) : Prop :=
  ∀ (i j q : ℤ) (h : i+j = q) (a : U.space i) (z : sections U D),
    (sectionScale M a.val z).val q = omegaMulTo a h (z.val j)

theorem SectionMultiplication.unique {M N : Module R (sections U D)}
    (hm : SectionMultiplication M) (hn : SectionMultiplication N) (L : Internal U)
    (x : R) (z : sections U D) : sectionScale M x z = sectionScale N x z := by
  obtain ⟨T,hT⟩ := L.decompose x
  have expand (m : Module R (sections U D)) :
      sectionScale m x z = ∑ i ∈ T, sectionScale m (L.proj i x) z := by
    let := m
    change x • z = ∑ i ∈ T, (L.proj i x) • z
    rw [← Finset.sum_smul,hT]
  rw [expand M,expand N]
  refine Finset.sum_congr rfl fun i _ => Subtype.ext (funext fun q => ?_)
  have h : i+(q-i) = q := by omega
  exact (hm i (q-i) q h (L.projection i x) z).trans (hn i (q-i) q h (L.projection i x) z).symm

namespace Generates
variable {w : Omega U D p} (hw : Generates w) (L : Internal U)

theorem sectionsEquiv_mul (i j q : ℤ) (h : i+j=q) (a : U.space i) (x : R) :
    (hw.sectionsEquiv L (a.val*x)).val q = omegaMulTo a h ((hw.sectionsEquiv L x).val j) := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k+p := ⟨j-p,(sub_add_cancel _ _).symm⟩
  have he : q = i+k+p := by omega
  subst he
  have hp : L.projection (i+k) (a.val*x) =
      ⟨a.val*(L.projection k x).val,U.mul a.property (L.projection k x).property⟩ := by
    apply Subtype.ext
    change L.proj (i+k) (a.val*x) = a.val * L.proj k x
    rw [L.times a.property,show i+k-i = k by omega]
  change (hw.toSections L (a.val*x)).val (i+k+p) =
    omegaMulTo a h ((hw.toSections L x).val (k+p))
  rw [hw.component,hw.component,hp]
  exact hw.equiv_mul a (L.projection k x)

@[instance_reducible] def sectionModule (hw : Generates w) (L : Internal U) : Module R (sections U D) :=
  (hw.sectionsEquiv L).symm.toAddEquiv.module R

def moduleEquiv (hw : Generates w) (L : Internal U) :
    letI := hw.sectionModule L
    R ≃ₗ[R] sections U D :=
  ((hw.sectionsEquiv L).symm.toAddEquiv.linearEquiv R).symm

theorem section_tower :
    letI := hw.sectionModule L
    IsScalarTower K R (sections U D) := by
  let := hw.sectionModule L
  refine ⟨fun c a z => ?_⟩
  obtain ⟨x,rfl⟩ := (hw.moduleEquiv L).surjective z
  rw [← map_smul, ← map_smul,smul_assoc]
  exact map_smul (hw.sectionsEquiv L) c (a • x)

theorem section_multiplication : SectionMultiplication (hw.sectionModule L) := by
  let := hw.sectionModule L
  intro i j q h a z
  obtain ⟨x,rfl⟩ := (hw.moduleEquiv L).surjective z
  change (a.val • hw.moduleEquiv L x).val q = _
  rw [← map_smul]
  exact hw.sectionsEquiv_mul L i j q h a x

theorem moduleEquiv_component (x : R) (i : ℤ) :
    letI := hw.sectionModule L
    (hw.moduleEquiv L x).val (i+p) = omegaMul (L.projection i x) w :=
  hw.sectionsEquiv_component L x i

end Generates
end
end CharTwo.Canonical
