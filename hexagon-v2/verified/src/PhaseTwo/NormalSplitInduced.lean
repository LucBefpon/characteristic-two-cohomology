import PhaseTwo.NormalSplitRight

/-! # All weights commute with scalar extension for the split induced modules -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open UpperField HeightField
variable [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive) (d : F.Data)

open AddMonoidAlgebra
include hs red

theorem laws (μ : F.P) (a : A) :
    a ∈ induced d μ ↔
      a ∈ (lower hs red d).incl.invariants G.rightRegular ∧ Weight σ G.rightRegular (-μ) a := by
  let b := Scalar.Extends.original K L A
  have he := right_scalar (G := G) (L := L)
  have ht := HeightKernel.along_scalar b he σ
  have hu := invariant_spaces b he (lower hs red d).incl
  have hv := lower_equation hs red d (Scalar.incl K L A a)
  have hw := torus_equation hs red d (Scalar.incl K L A a) μ
  change _ ∈ (((lower hs red d).incl.scalarExtension L).invariants
      (G.extendField L).rightRegular).toSubmodule ↔ _ at hv
  rw [← hu,mem_ground_extend] at hv
  rw [ht] at hw
  rw [induced_iff]
  constructor
  · intro h
    refine ⟨hv.mpr h.2.1,?_⟩
    obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
    have hl := eigen_part b ht (a := single (-μ) (1:K))
      ((torus_equation hs red d (Scalar.incl K L A a) μ).mpr h.2.2) p
    rwa [b.part_apply,hp,one_smul] at hl
  rintro ⟨h,w⟩
  refine ⟨⟨Scalar.incl K L A a,rfl⟩,hv.mp h,hw.mp ?_⟩
  unfold Weight at w
  rw [w,b.coactionMap_tmul]

theorem sections_base (μ : F.P) :
    (induced d μ).baseChange L = d.inducedSpace μ := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (sections d μ y).property
  intro hx
  have h := d.mem_inducedSpace.mp hx
  let b := Scalar.Extends.original K L A
  have he := right_scalar (G := G) (L := L)
  have hu := (lower_equation hs red d x).mpr h.2.1
  have ht := (torus_equation hs red d x μ).mpr h.2.2
  have hw := (invariants_iff _ _ x).mp hu
  apply (ABFamily.piece_iff _ _).mpr
  intro p
  rw [← original_part,laws hs red d]
  exact ⟨(invariants_iff _ _ _).mpr
    (eigen_part b (HeightKernel.along_scalar b he (lower hs red d).incl) (a := 1) hw p),
    eigen_part b (HeightKernel.along_scalar b he σ) ht p⟩

theorem sections_onto (μ : F.P) :
    Function.Surjective (sections d μ) := by
  intro x
  obtain ⟨a,ha⟩ := x.property.1
  change (G.extendField L).regular a = x.val at ha
  have hm : a ∈ (induced d μ).baseChange L := by
    rw [sections_base hs red d,d.mem_inducedSpace,ha]
    exact x.property
  obtain ⟨t,ht⟩ := hm
  exact ⟨t,Subtype.ext (by
    change (G.extendField L).regular ((induced d μ).subtype.baseChange L t) = _
    rw [ht,ha])⟩

def sections_equiv (μ : F.P) : L ⊗[K] induced d μ ≃ₗ[L] d.nabla μ :=
  LinearEquiv.ofBijective _ ⟨sections_injective
    ((G.extendField L).separating_of_smooth (red.extendField L).smooth) d μ,
    sections_onto hs red d μ⟩

theorem section_rank (μ : F.P) :
    Module.Finite K (induced d μ) ∧ Module.finrank K (induced d μ) = Module.finrank L (d.nabla μ) :=
  sections_size (red := red) d μ (sections_onto hs red d μ)

end PhaseTwo.NormalSplit
