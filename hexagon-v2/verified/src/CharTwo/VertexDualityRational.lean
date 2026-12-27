import CharTwo.VertexDualitySubstitution
import CharTwo.VertexDualityCharacter
import CharTwo.VertexStageVary

/-!
# Rationality of the equivariant polynomial presentation

Regularity is tested on the variables, extended to all polynomials and
used to construct an algebra coaction on the ambient polynomial algebra.
-/
namespace CharTwo.Canonical.Ambient.Family
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R J σ : Type} [Field K] [CommRing R] [Algebra K R]
    {W : IndexedAlgebra K R ℤ} {ι : J → Type} {a : J → ℕ}
    (b : ∀ j, Module.Basis (ι j) K (W.space (a j)))
    {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} {Y : G.AlgebraAction R}
    (h : Graded W Y) (o : J) (r : σ → W.space (a o)) (g : G.Point K)

open AffineGroup Stage

theorem regular_lift (σ : Type) (j : J) (x : W.space (a j)) :
    Stage.Regular (fun g => lift b σ j (h.scalar g _ x)) := by
  have hr : Stage.Regular (fun g => h.scalar g _ x) :=
    Stage.Regular.inject (W.space _).subtype (W.space _).subtype_injective
      (Stage.Regular.ring Y x.val)
  exact hr.map (lift b σ j)

theorem regular_var (i : (Sigma ι) ⊕ σ) :
    Stage.Regular (fun g => subst b h o r g (vars K σ (Sigma ι) i)) := by
  cases i with
  | inl i =>
    exact (regular_lift b h σ i.1 (b i.1 i.2)).congr fun g => by rw [vars_inl,subst_X]
  | inr s =>
    exact ((Stage.Regular.const (difference b o r s)).add (regular_lift b h σ o (r s))).congr
      fun g => by rw [vars_inr,subst_CX]

theorem regular_poly (p : PolyRing K σ (Sigma ι)) :
    Stage.Regular (fun g => subst b h o r g p) := by
  obtain ⟨q,rfl⟩ := (flatten K σ (Sigma ι)).surjective p
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine (Stage.Regular.const (algebraMap K _ c)).congr fun g => ?_
    change _ = subst b h o r g (flatten K σ (Sigma ι) (algebraMap K _ c))
    rw [AlgEquiv.commutes,AlgHom.commutes]
  | add f p hf hp => exact (hf.add hp).congr fun g => by rw [map_add,map_add]
  | mul_X f i hf =>
    exact (Stage.Regular.smul hf (regular_var b h o r i)).congr fun g => by
      rw [map_mul,map_mul]; rfl

theorem regular : AlgebraAction.Regular (pointAction b h o r) := by
  intro p
  obtain ⟨t,ht⟩ := regular_poly b h o r p
  exact ⟨t,fun g => (specialize_apply g t).trans (ht g)⟩

theorem linear (p : PolyRing K σ (Sigma ι)) (hp : p ∈ linearForms K σ (Sigma ι)) :
    subst b h o r g p ∈ linearForms K σ (Sigma ι) := by
  refine forms_substitution _ (fun i => ?_) (fun s => ?_) hp
  · rw [subst_X]
    exact lift_mem _ _ _ _
  rw [subst_CX,difference]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (CX_mem _) (lift_mem _ _ _ _)) (lift_mem _ _ _ _)

theorem graded (j : ℤ) (p : PolyRing K σ (Sigma ι))
    (hp : p ∈ (polynomials K σ (a o) (fun i : Sigma ι => a i.1)).space j) :
    subst b h o r g p ∈ (polynomials K σ (a o) (fun i : Sigma ι => a i.1)).space j := by
  refine graded_substitution _ (fun i => ?_) (fun s => ?_) hp
  · rw [subst_X]
    exact lift_pure b σ (a o) _ _
  rw [subst_CX,difference]
  exact Submodule.add_mem _ (Submodule.sub_mem _
    (weighted_C _ _ (weighted_X (ground K) (fun _ : σ => a o) s))
    (lift_pure b σ (a o) o _)) (lift_pure b σ (a o) o _)

theorem central (hc : CentralTrivial Y) (hg : ∀ u, g*u = u*g) :
    subst b h o r g = AlgHom.id K _ := by
  have he (i : ℤ) (x : W.space i) : h.scalar g i x = x := Subtype.ext (hc g hg _)
  apply variable_ext
  · intro i
    rw [subst_X,he,lift_basis]
    rfl
  intro s
  rw [subst_CX,he,difference,sub_add_cancel]
  rfl

end
end CharTwo.Canonical.Ambient.Family
