import PhaseTwo.ManuscriptUnionProjection
import PhaseTwo.ManuscriptUnionSymbols
import PhaseTwo.ManuscriptOrbitIntersection

/-!
# Proposition 8.2 for the actual reduced invariant closed sets

A single ambient identification is used for all restrictions in a row.
There is no lifting or good-filtration hypothesis. The prime case also
specifies the face, the two dimensions and the singularity properties.
-/
namespace PhaseTwo.ManuscriptUnion
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.ManuscriptOrbit
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000
universe u

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {I : Ideal B} {Y : G.AlgebraAction (B ⧸ I)}
    {red : G.Reductive}

theorem common (red : G.Reductive) (u : d.UpperIso (G.cupUntwist red.smooth)) : Common red u :=
  common_weight red u

theorem prime_face (e : Evaluation red X) (he : X.Equivariant Y (Ideal.Quotient.mkₐ K I))
    (hp : I.IsPrime) (hs : Function.Surjective (row e he))
    (x : Null G) (hk : ∀ b, row e he b = 0 ↔ lieU red x b = 0) (d : F.Data) :
    ∃! J : Finset F.P, OppositionStable d J ∧ FaceConclusion.{u} red d J Y (row e he) := by
  let := ((CharTwo.theoremA K).at_group G red).cohomology_ring.finite
  have hf : Algebra.FiniteType K Y.firstInvariants := by
    apply Algebra.FiniteType.of_surjective ((quotientMap he).comp e.equiv.toAlgHom)
    intro b
    obtain ⟨a,ha⟩ := hs (Untwist.of K _ b)
    exact ⟨a.val,congrArg (Untwist.of K _).symm ha⟩
  have p := lift_quotients hs (lieU_surj red x) (row_equivariant e he) (lieU_equiv red x)
    hk (lift_lie red d x)
  obtain ⟨J,⟨hj,hl,hg⟩,hu⟩ := paired_face.{u} red d x
  have hsurv (u : d.UpperIso (G.cupUntwist red.smooth)) (i : d.Λ) :
      i ∈ survivingWeights u (row e he) ↔ i.val ∈ face d J := by
    rw [survive_quotients u hk]
    exact hl.survives u i
  refine ⟨J,⟨hj,face_conclusion red Y (row_equivariant e he) p hf hj hsurv⟩,?_⟩
  rintro L ⟨hL,r⟩
  let := coord_domain red x
  let := group_domain red x
  have finL := hl.ring.finite
  have finG := hg.ring.finite
  have h₁ (u : d.UpperIso (G.cupUntwist red.smooth)) (i : d.Λ) :
      i ∈ survivingWeights u (lieU red x) ↔ i.val ∈ face d L := by
    rw [← survive_quotients u hk]
    exact r.survives u i
  have h₂ (u : d.UpperIso (G.cupUntwist red.smooth)) (i : d.Λ) :
      i ∈ survivingWeights u (groupU red x) ↔ i.val ∈ face d L := by
    rw [← survive_quotients u (untwist_ker red x)]
    exact h₁ u i
  exact hu L ⟨hL,face_conclusion red _ (lieU_equiv red x) (lift_lie red d x) finL hL h₁,
    face_conclusion red _ (groupU_equiv red x) (lift_group red d x) finG hL h₂⟩

def Subsets (e : Evaluation red X) (d : F.Data) : Prop :=
  ∀ I : Ideal B, I.IsRadical → (∀ g : G.Point K, ∀ a ∈ I, X.act g a ∈ I) →
    (∃ Y : G.AlgebraAction (B ⧸ I), X.Equivariant Y (Ideal.Quotient.mkₐ K I)) ∧
    ∀ (Y : G.AlgebraAction (B ⧸ I)) (he : X.Equivariant Y (Ideal.Quotient.mkₐ K I)),
      X.lieInvariants.map (Ideal.Quotient.mkₐ K I) = Y.lieInvariants ∧
      (∀ (p : d.UpperIso (G.cupUntwist red.smooth)) (v : d.HeightIso (G.cupUntwist red.smooth)),
        Projection p v (row_equivariant e he)) ∧
      (I.IsPrime → ∃! J : Finset F.P, OppositionStable d J ∧
        FaceConclusion.{u} red d J Y (row e he))

theorem lie_subsets (red : G.Reductive) (d : F.Data) : Subsets.{u} (lieEvaluation red) d := by
  intro I hI hi
  obtain ⟨hex,hr⟩ := (restriction red).1 I hI hi
  refine ⟨hex,fun Y he => ⟨hr Y he,fun p v =>
    projection _ (cone_restriction red (common red p) v hI hi he),?_⟩⟩
  intro hp
  obtain ⟨x,hx⟩ := cone_prime red hp hi
  refine prime_face _ he hp (row_surj _ _ (hr Y he)) x ?_ d
  intro b
  rw [row_zero,lie_zero,hx]
  change (red.extEvaluation (G.barExt b.val)).val ∈ I ↔ _
  rw [red.extEvaluation_bar]
  rfl

theorem group_subsets (red : G.Reductive) (d : F.Data) : Subsets.{u} (groupEvaluation red) d := by
  intro I hI hi
  obtain ⟨hex,hr⟩ := (restriction red).2 I hI hi
  refine ⟨hex,fun Y he => ⟨hr Y he,fun p v =>
    projection _ (group_restriction red (common red p) v hI hi he),?_⟩⟩
  intro hp
  obtain ⟨x,hx⟩ := group_prime red hp hi
  refine prime_face _ he hp (row_surj _ _ (hr Y he)) x ?_ d
  intro b
  rw [row_zero,untwist_ker]
  change G.evalT (splitting red (G.barExt b.val)) ∈ I ↔ cupG red x b.val = 0
  rw [← Subtype.val_inj,cupG_apply,Subalgebra.coe_zero,← hx]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

theorem proposition8_2 (red : G.Reductive) :
    Nonempty G.Flag ∧ ∀ F : G.Flag, Nonempty F.Data ∧ ∀ d : F.Data,
      Nonempty (d.UpperIso (G.cupUntwist red.smooth)) ∧
      Nonempty (d.HeightIso (G.cupUntwist red.smooth)) ∧
      Subsets.{u} (lieEvaluation red) d ∧ Subsets.{u} (groupEvaluation red) d := by
  obtain ⟨hF,hd⟩ := root_data_existence K G red
  refine ⟨hF,fun F => ⟨hd F,fun d => ?_⟩⟩
  have b := (CharTwo.theoremB K G red F d).cohomology_weights
  exact ⟨b.upper,b.height,lie_subsets red d,group_subsets red d⟩

end
end PhaseTwo.ManuscriptUnion
