import PhaseTwo.RepCFaceJoint

/-!
# Weight multiplicities of the degree pieces of the face algebra

This comparison uses the coefficient projections of the affine group
representations on the actual spaces of sections.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C}

open CharTwo.Extension

variable (sep : G.separating) {Z : G.AlgebraAction (cartanFace d J)}
    {μ : F.P} {q : ℤ}

theorem section_in_joint (h : FaceTranslates d J Z) {i : FaceData.face d J}
    (hi : d.degree i.val = q) {x : d.nabla i.val}
    (hx : x ∈ d.weight (Induced.rep sep d.weights i.val) μ) :
    (cartanFaceFamily d J).incl i x ∈ face_joint d J Z q μ := by
  constructor
  · intro j hj
    erw [IndexedAlgebra.incl_val,AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (show j ≠ i from fun e => hj (e.symm ▸ hi))]
  intro g hg
  erw [(Representation.intertwines_points sep _ _ _).mp (face_incl sep h i),
    hx g hg,map_smul]
  rfl

theorem joint_section (h : FaceTranslates d J Z) {z : cartanFace d J}
    (hz : z ∈ face_joint d J Z q μ) (i : FaceData.face d J) :
    (cartanFaceFamily d J).component i z ∈ d.weight (Induced.rep sep d.weights i.val) μ := by
  intro g hg
  erw [(Representation.intertwines_points sep _ _ _).mp (face_component sep h i),
    hz.2 g hg,map_smul]
  rfl

theorem face_joint_equiv (h : FaceTranslates d J Z)
    (I : Finset (FaceData.face d J)) (hi : ∀ i, i ∈ I ↔ d.degree i.val = q)
    (μ : F.P) :
    Nonempty (face_joint d J Z q μ ≃ₗ[K]
      (∀ i : I, d.weight (Induced.rep sep d.weights i.val.val) μ)) := by
  let p : face_joint d J Z q μ →ₗ[K]
      (∀ i : I, d.weight (Induced.rep sep d.weights i.val.val) μ) :=
    LinearMap.pi fun i => (((cartanFaceFamily d J).component i.val).comp
      (face_joint d J Z q μ).subtype).codRestrict _ fun x => joint_section sep h x.property i.val
  refine ⟨LinearEquiv.ofBijective p ⟨?_,?_⟩⟩
  · intro x y he
    apply Subtype.ext
    apply Indexed.ext
    intro i
    by_cases hj : d.degree i.val = q
    · let j : I := ⟨i,(hi i).mpr hj⟩
      exact congrArg (fun z : d.weight (Induced.rep sep d.weights i.val) μ => z.val.val)
        (congrFun he j)
    exact (x.property.1 i hj).trans (y.property.1 i hj).symm
  intro f
  let g (i : I) := (cartanFaceFamily d J).incl i.val (f i).val
  have hm (i : I) : g i ∈ face_joint d J Z q μ :=
    section_in_joint sep h ((hi _).mp i.property) (f i).property
  refine ⟨⟨∑ i, g i,Submodule.sum_mem _ (fun i _ => hm i)⟩,?_⟩
  funext j
  apply Subtype.ext
  change (cartanFaceFamily d J).component j.val (∑ i, g i) = (f j).val
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact IndexedAlgebra.component_incl _ _ _
  intro i _ hi
  exact IndexedAlgebra.component_other _ (fun he => hi (Subtype.ext he.symm)) _

theorem face_joint_rank (h : FaceTranslates d J Z)
    (I : Finset (FaceData.face d J)) (hi : ∀ i, i ∈ I ↔ d.degree i.val = q)
    (hf : ∀ i : d.Λ, Module.Finite K (d.nabla i.val)) (μ : F.P) :
    Module.finrank K (face_joint d J Z q μ) =
      ∑ i ∈ I, Module.finrank K (d.schemeWeight (Induced.rep sep d.weights i.val) μ) := by
  obtain ⟨e⟩ := face_joint_equiv sep h I hi μ
  let hv (i : I) : Module.Finite K (d.weight (Induced.rep sep d.weights i.val.val) μ) := by
    let : Module.Finite K (d.nabla i.val.val) := hf (faceToΛ d J i.val)
    exact inferInstanceAs (Module.Finite K (d.weight (Induced.rep sep d.weights i.val.val) μ))
  rw [e.finrank_eq,Module.finrank_pi_fintype]
  refine (Finset.sum_attach I (fun i : FaceData.face d J =>
    Module.finrank K (d.weight (Induced.rep sep d.weights i.val) μ))).trans ?_
  exact Finset.sum_congr rfl fun i _ => congrArg
    (fun S : Submodule K (d.nabla i.val) => Module.finrank K S)
    (d.schemeWeight_eq (Induced.rep sep d.weights i.val) μ).symm


end PhaseTwo.Rep
