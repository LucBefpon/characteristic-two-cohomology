import CanonicalOrbitAdjunction
import CanonicalOrbitNatural

/-!
# Rational coinduction on canonical sections

Carry the representation across the section equivalence and check its
action by evaluation on every argument. The formula identifies the
action on the whole relative Hom, even for nonhomogeneous elements.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.Vertex.Injective
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing B] [CommRing R] [Algebra K B] [Algebra K R]
    [Algebra B R] [IsScalarTower K B R]
    {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K B ℤ}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction B}
    {n : ℕ} {j e : ℤ} {v : Omega V n e} {w : Omega U n j}

/-- Evaluation specifies the action on Hom, componentwise action on
both section spaces, and equivariance on all test algebras. -/
def HomAction (hX : Graded U X) (hY : Graded V Y)
    [Module R (sections U n)] [Module B (sections V n)] [IsScalarTower K R (sections U n)]
    (Φ : sections U n ≃ₗ[R] Coind B R (sections V n)) : Prop :=
  let H := Coind B R (sections V n)
  letI : Module K H := Module.compHom H (algebraMap K R)
  letI : IsScalarTower K R H := IsScalarTower.of_compHom K R H
  ∃ (P : G.Representation (sections U n)) (Q : G.Representation (sections V n))
    (W : G.Representation H),
    (∀ g ξ i, (P.onPoints g ξ).val i = hX.omegaAction n i g (ξ.val i)) ∧
    (∀ g η i, (Q.onPoints g η).val i = hY.omegaAction n i g (η.val i)) ∧
    (∀ g (f : H) z, W.onPoints g f (X.act g z) = Q.onPoints g (f z)) ∧
    P.TestMap W (Φ.restrictScalars K).toLinearMap ∧
    W.TestMap P (Φ.restrictScalars K).symm.toLinearMap

theorem hom_action (sep : G.separating) (T : Internal V) (L : Internal U)
    (hX : Graded U X) (hY : Graded V Y)
    (hv : Generates v) (hw : Generates w)
    (fg : ∀ g, hX.omegaAction n j g w = w) (fb : ∀ g, hY.omegaAction n e g v = v)
    {t : R →ₗ[B] B} (ht : X.rep.TestMap Y.rep (t.restrictScalars K)) :
    letI := hw.sectionModule L
    letI := hv.sectionModule T
    letI := hw.section_tower L
    ∀ Φ : sections U n ≃ₗ[R] Coind B R (sections V n),
      (∀ a z, Φ (hw.sectionsEquiv L a) z = hv.sectionsEquiv T (t (z*a))) →
      HomAction hX hY Φ := by
  let := hw.sectionModule L
  let := hv.sectionModule T
  let := hw.section_tower L
  intro Φ hΦ
  unfold HomAction
  intro H
  let : Module K H := Module.compHom H (algebraMap K R)
  let : IsScalarTower K R H := IsScalarTower.of_compHom K R H
  obtain ⟨P,hP,_,hp,_⟩ := hw.section_representation L hX fg
  obtain ⟨Q,hQ,_,hq,_⟩ := hv.section_representation T hY fb
  obtain ⟨W,hW,hf,hb⟩ := along_equiv sep P (Φ.restrictScalars K)
  refine ⟨P,Q,W,hP,hQ,?_,hf,hb⟩
  intro g f z
  obtain ⟨ξ,rfl⟩ := Φ.surjective f
  obtain ⟨a,rfl⟩ := (hw.sectionsEquiv L).surjective ξ
  have hp' : P.onPoints g (hw.sectionsEquiv L a) = hw.sectionsEquiv L (X.act g a) := by
    have h := (Representation.intertwines_points sep _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr hp) g a
    rw [AlgebraAction.act_rep] at h
    exact h
  have hq' (b : B) : Q.onPoints g (hv.sectionsEquiv T b) = hv.sectionsEquiv T (Y.act g b) := by
    have h := (Representation.intertwines_points sep _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr hq) g b
    rw [AlgebraAction.act_rep] at h
    exact h
  have ht' (u : R) : Y.act g (t u) = t (X.act g u) := by
    have h := (Representation.intertwines_points sep _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr ht) g u
    rw [AlgebraAction.act_rep,AlgebraAction.act_rep] at h
    exact h
  have hW' (η : sections U n) : W.onPoints g (Φ η) = Φ (P.onPoints g η) := hW g η
  rw [hW',hp',hΦ,hΦ,hq',ht',map_mul (X.act g)]

#print axioms CanonicalOrbit.hom_action

end
end CanonicalOrbit
