import PhaseTwo.RepCFaceProjection

/-!
# Simultaneous height, internal degree, and torus weight

The coaction on the graded algebra permits lifting each internally homogeneous
torus weight space without a splitting of the group representation.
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

open CharTwo.Vertex.Regular

variable {P : G.AlgebraAction (d.GrW Y)} {μ : F.P}

theorem height_component (hP : RationalHeight d Y P) (m : ℤ) (g : G.Point K)
    (z : d.GrW Y) :
    P.act g ((d.heightFiltration Y).component m z) =
      (d.heightFiltration Y).component m (P.act g z) := by
  induction z using (d.heightFiltration Y).induction with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | hom n x =>
    by_cases e : m = n
    · subst n
      rw [Increasing.component_term,height_act hP]
      exact (Increasing.component_term _ _ _).symm
    rw [Increasing.component_other _ e,map_zero,height_act hP]
    exact (Increasing.component_other _ e _).symm

theorem height_component_weight (hP : RationalHeight d Y P) (m : ℤ)
    {z : d.GrW Y} (hz : z ∈ d.weight P.rep μ) :
    (d.heightFiltration Y).component m z ∈ d.weight P.rep μ := by
  intro g hg
  rw [P.act_rep,height_component hP,← P.act_rep,hz g hg,map_smul]

theorem leading_eigen (hP : RationalHeight d Y P) {m : ℤ} {x : C} (hx : x ∈ d.W Y.rep m)
    (hw : x ∈ d.weight Y.rep μ) : d.leading Y m x hx ∈ d.weight P.rep μ := by
  intro g hg
  have ht : (⟨Y.act g x,d.W_act Y hx g⟩ : (d.heightFiltration Y).space m) =
      d.weights.χ μ g • (⟨x,hx⟩ : (d.heightFiltration Y).space m) :=
    Subtype.ext ((Y.act_rep g x).symm.trans (hw g hg))
  rw [P.act_rep,leading,height_act hP,leading,ht,map_smul]

theorem leading_project (hP : RationalHeight d Y P) {m : ℤ} {x : C} (hx : x ∈ d.W Y.rep m)
    (hw : d.leading Y m x hx ∈ d.weight P.rep μ) :
    ∃ hp : (d.split Y.rep).proj μ x ∈ d.W Y.rep m,
      d.leading Y m ((d.split Y.rep).proj μ x) hp = d.leading Y m x hx := by
  have hp := (d.split Y.rep).proj_mem (S := d.W Y.rep m)
    (fun t _ => (d.split Y.rep).level_stable m t) hx μ
  refine ⟨hp,((d.heightFiltration Y).term_eq_iff ⟨_,hp⟩ ⟨_,hx⟩).mpr ?_⟩
  apply (d.split Y.rep).project_mod (S := d.W Y.rep (m-1))
    (fun t _ => (d.split Y.rep).level_stable _ t) (x := x) (i := μ)
  intro g hg
  rw [Y.act_rep]
  apply ((d.heightFiltration Y).term_eq_iff ⟨_,d.W_act Y hx g⟩
    (d.weights.χ μ g • (⟨x,hx⟩ : (d.heightFiltration Y).space m))).mp
  rw [map_smul]
  exact (height_act hP g m ⟨x,hx⟩).symm.trans ((P.act_rep _ _).symm.trans (hw g hg))

abbrev face_joint (d : F.Data) (J : Finset F.P) (Z : G.AlgebraAction (cartanFace d J))
    (q : ℤ) (μ : F.P) := cartanFacePiece d J d.degree q ⊓ d.weight Z.rep μ

variable {Z : G.AlgebraAction (cartanFace d J)} {HC : ℤ → C → Prop}

theorem face_joint_space (E : Transfer.Associated K (d.heightFiltration Y) (faceDegreePart d J) HC)
    (hP : RationalHeight d Y P) (he : RationalArrow Z P E.equiv.toAlgHom)
    (M : Grading (algebraMap K C) HC) (q : ℤ) (μ : F.P)
    (hs : ∀ g ∈ d.weights.torus, ∀ y ∈ M.part q, Y.rep.onPoints g y ∈ M.part q) :
    E.Subspace q (face_joint d J Z q μ) (M.part q ⊓ d.weight Y.rep μ)
      ((d.split Y.rep).proj μ) := by
  have h₁ : PointEquivariant Z P E.equiv.toAlgHom := PointEquivariant.of_equivariant he.equivariant
  have h₂ : PointEquivariant P Z E.equiv.symm.toAlgHom := PointEquivariant.of_equivariant he.symm.equivariant
  have hw (z : cartanFace d J) : z ∈ d.weight Z.rep μ ↔ E.equiv z ∈ d.weight P.rep μ := by
    constructor
    · exact h₁.map_weight
    intro h
    have hh := h₂.map_weight h
    rwa [AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] at hh
  refine ⟨fun _ hz => hz.1,?_,fun y hy => ⟨(d.split Y.rep).proj_mem hs hy μ,
    (d.split Y.rep).weight_proj μ y⟩,?_,?_⟩
  · intro n x hx
    refine ⟨E.project (faceDegreeGrading d J) hx.1 n,(hw _).mpr ?_⟩
    rw [E.equiv_proj]
    exact height_component_weight hP _ ((hw _).mp hx.2)
  · intro n x y hr hx
    obtain ⟨hy,hz⟩ := hr
    have hv : d.leading Y n y hy ∈ d.weight P.rep μ := by
      unfold leading
      rw [hz]
      exact (hw _).mp hx.2
    obtain ⟨hp,hh⟩ := leading_project hP hy hv
    exact ⟨hp,hh.trans hz⟩
  intro n x y hr hy
  refine ⟨hr.of_degree M hy.1,(hw _).mpr ?_⟩
  obtain ⟨h,hz⟩ := hr
  rw [← hz]
  exact leading_eigen hP h hy.2


end PhaseTwo.Rep
