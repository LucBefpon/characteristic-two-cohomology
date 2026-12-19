import CharTwo.VertexStageVary
import CharTwo.VertexDirectSupport
import CharTwo.VertexDirectAction

/-!
# Regular families of inverse-semilinear operators on presentations

Given a regular family on the source, lift its values on a finite set of
free generators along a linear splitting. Restriction gives a regular
family on the relations. The choices need satisfy no group law.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open AffineGroup Direct
set_option autoImplicit false
variable {K R A M : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {L : Internal U}
    {X : G.AlgebraAction R}

structure Family (X : G.AlgebraAction R) (M : Type) [AddCommGroup M]
    [Module K M] [Module R M] where
  op : G.Point K → Module.End K M
  twist : ∀ (g : G.Point K) (a : R) (x : M), op g (a • x) = X.act g⁻¹ a • op g x
  regular : ∀ x, Regular (fun g => op g x)

namespace Family
variable [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
    (P : Presentation L M) (Y : Family X M)

def source (h : Graded U X) (m : ℕ) : Family X (Source U m) where
  op g := (onSource h g⁻¹ m).toLinearMap
  twist g a b := onSource_smul h g⁻¹ a b
  regular := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ x
    exact ((Regular.ring X a).inverse.map (quotient U m).toLinearMap)

theorem lift :
    ∃ F : Family X (P.index → R), ∀ g x, P.form (F.op g x) = Y.op g (P.form x) := by
  obtain ⟨s,hs⟩ := (P.form.restrictScalars K).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.onto)
  have e (x : M) : P.form (s x) = x := LinearMap.congr_fun hs x
  let T (g : G.Point K) : Module.End K (P.index → R) := {
    toFun x := ∑ i, X.act g⁻¹ (x i) • s (Y.op g (P.vector i))
    map_add' x y := by simp only [Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
    map_smul' c x := by
      simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_assoc,Finset.smul_sum] }
  have hT (g : G.Point K) (a : R) (x : P.index → R) :
      T g (a • x) = X.act g⁻¹ a • T g x := by
    change (∑ i, X.act g⁻¹ (a • x i) • s (Y.op g (P.vector i))) =
      X.act g⁻¹ a • ∑ i, X.act g⁻¹ (x i) • s (Y.op g (P.vector i))
    simp only [smul_eq_mul,map_mul,mul_smul,Finset.smul_sum]
  have hr (x : P.index → R) : Regular (fun g => T g x) :=
    Regular.sum Finset.univ (fun g i => X.act g⁻¹ (x i) • s (Y.op g (P.vector i)))
      (fun i => (Regular.ring X (x i)).inverse.smul ((Y.regular _).map s))
  refine ⟨⟨T,hT,hr⟩,fun g x => ?_⟩
  change P.form (∑ i, X.act g⁻¹ (x i) • s (Y.op g (P.vector i))) = _
  rw [map_sum]
  simp only [map_smul,e]
  rw [Presentation.form,Fintype.linearCombination_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => (Y.twist g (x i) (P.vector i)).symm

def restrict (F : Family X (P.index → R))
    (H : ∀ g x, P.form (F.op g x) = Y.op g (P.form x)) :
    Family X P.relations where
  op g := (F.op g).restrict (p := P.relations.restrictScalars K)
    (q := P.relations.restrictScalars K) (fun x hx => show P.form (F.op g x) = 0 by
      rw [H,show P.form x = 0 from hx,map_zero])
  twist g a x := Subtype.ext (F.twist g a x.val)
  regular x := Regular.inject (P.relations.subtype.restrictScalars K)
    P.relations.subtype_injective (F.regular x.val)

end Family
end
end CharTwo.Canonical.Stage
