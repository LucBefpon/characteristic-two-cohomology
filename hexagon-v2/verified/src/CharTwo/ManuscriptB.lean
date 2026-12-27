import CharTwo.DerivedGraded
import CharTwo.FirstModels
import CharTwo.SymbolCanonicalAudit
import CharTwo.SymbolIndexAudit

/-!
# Weights and degrees for self-Ext and inversion Tate cohomology

The two input choices are a maximal torus and a positive Borel.
The result supplies their opposite and all indexing data. The weight
spaces, algebra actions, good filtrations and canonical generator have
their rational meanings, including on nonreduced test algebras.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag}

open Canonical CharTwo.Lattice Flag.Data

namespace Flag.Data
variable (d : F.Data) (h : G.Reductive)

structure WeightsAndDegrees : Prop where
  models : G.FirstModels
  tate_dimension : ringKrullDim G.T = d.D
  ext_dimension : ringKrullDim G.FirstExt = d.D
  tate : d.SchemeWeights h (G.tateUntwist h.smooth)
  ext : d.SchemeWeights h (G.extUntwist h.smooth)
  cohomological : d.ExtGradedComparison h
  character : d.ExtCharacter h
  canonical : G.extAction_graded.RationalShift d.D d.D
  lowest : LowestLine G.extGrading d.D d.D

theorem weights_and_degrees : d.WeightsAndDegrees h := by
  have t := d.schemeTheoremB h
  obtain ⟨hw,hl,_⟩ := d.derived_rational_shift h
  exact ⟨G.firstModels,t.original.tate_dimension,
    (ringKrullDim_eq_of_ringEquiv G.barExt.symm.toRingEquiv).trans t.original.cohomology_dimension,
    t.tate,d.ext_weights h,d.ext_graded h,d.ext_character h,hw,hl⟩

/-- Independently specified root, dominance and induction conventions. -/
structure IndexConventions : Prop where
  cascade : ∀ S, d.ComponentCascade d.roots S ↔ S = d.cascade
  dominant : ∀ i, d.Dominant i ↔ ∀ b ∈ simpleRoots d.roots, 0 ≤ Lattice.pair i (d.coroot b)
  sections : ∀ i (f : G.Point K → K), f ∈ d.nabla i ↔ G.Regular f ∧
    ∀ (g : G.Point K) (b : F.minus), f (g*b.val⁻¹) = (d.oppositeCharacter h i b : K)*f g

theorem index_conventions : d.IndexConventions h :=
  ⟨d.kostant_iff h,d.dominant_iff_simple h,fun i _ => d.nabla_iff_borel h i⟩

end Flag.Data

/-- Scope of the proof for a prescribed pair, before choosing an opposite. -/
def Torus.WeightsAt {r : ℕ} (T : G.Torus r) (h : G.Reductive)
    (ht : T.Maximal) {B : Subgroup (G.Point K)} (hb : G.Borel B) : Prop :=
  ∃! C : Subgroup (G.Point K), ∃ (hc : G.Borel C) (he : B ⊓ C = T.τ.range),
    let F : G.Flag := ⟨r,T,ht,B,C,hb,hc,he⟩
    Nonempty F.Data ∧ ∀ d : F.Data, d.IndexConventions h ∧ d.WeightsAndDegrees h

theorem Torus.weights_at {r : ℕ} (T : G.Torus r) (h : G.Reductive)
    (ht : T.Maximal) {B : Subgroup (G.Point K)} (hb : G.Borel B) (htb : T.τ.range ≤ B) :
    T.WeightsAt h ht hb := by
  obtain ⟨C,⟨hc,he⟩,hu⟩ := T.existsUnique_opposite h ht hb htb
  let F : G.Flag := ⟨r,T,ht,B,C,hb,hc,he⟩
  refine ⟨C,⟨hc,he,F.data_exists h,fun d => ⟨d.index_conventions h,d.weights_and_degrees h⟩⟩,?_⟩
  rintro D ⟨hd,hde,_⟩
  exact hu D ⟨hd,hde⟩

end
end CharTwo.AffineGroup

namespace CharTwo
open AffineGroup
set_option autoImplicit false

structure TheoremBOnExt : Prop where
  existence : RootDataExistence
  at_pair : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.Reductive)
    {r : ℕ} (T : G.Torus r) (ht : T.Maximal) (B : Subgroup (G.Point K)) (hb : G.Borel B),
    T.τ.range ≤ B → T.WeightsAt h ht hb
  at_flag : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.Reductive)
    (F : G.Flag) (d : F.Data), d.IndexConventions h ∧ d.WeightsAndDegrees h

theorem theoremBOnExt : TheoremBOnExt where
  existence := root_data_existence
  at_pair := by
    intro K _ _ _ A _ _ _ G h r T ht B hb htb
    exact T.weights_at h ht hb htb
  at_flag := by
    intro K _ _ _ A _ _ _ G h F d
    exact ⟨d.index_conventions h,d.weights_and_degrees h⟩

end CharTwo

#print axioms CharTwo.AffineGroup.Flag.Data.weights_and_degrees
#print axioms CharTwo.AffineGroup.Torus.weights_at
#print axioms CharTwo.theoremBOnExt
