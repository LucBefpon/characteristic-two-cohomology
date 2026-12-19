import CharTwo.SymbolFaithful
import CharTwo.ScalarReductive
import CharTwo.SmoothLift
import Mathlib.RingTheory.FinitePresentation

/-!
# A characterization of the reductivity hypothesis

The square-zero test is equivalent to lifting modulo arbitrary
nilpotent ideals. Over each geometric field, matrix unipotence in a
finite faithful regular action is equivalent to two-power order.
-/

namespace CharTwo.AffineGroup
open Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

/-- Formal smoothness using nilpotent thickenings of affine test schemes. -/
def LiftsNilpotents (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (I : Ideal R), IsNilpotent I →
    ∀ f : A →ₐ[K] R ⧸ I, ∃ g : A →ₐ[K] R, (Ideal.Quotient.mkₐ K I).comp g = f

theorem smooth_iff_lifts_nilpotents (G : AffineGroup K A) :
    G.Smooth ↔ LiftsNilpotents K A := by
  constructor
  · intro s R _ _ I hn f
    obtain ⟨n,hn⟩ := hn
    obtain ⟨g,hg⟩ := s.lift_pow I f n
    let q : R ⧸ I^(n+1) →ₐ[K] R := Ideal.Quotient.liftₐ _ (AlgHom.id K R) (by
      intro a ha
      rw [pow_succ,hn,zero_mul,Ideal.zero_eq_bot] at ha
      exact ha)
    refine ⟨q.comp g,?_⟩
    apply AlgHom.ext
    intro a
    have h := DFunLike.congr_fun hg a
    rw [AlgHom.comp_apply] at h
    rw [AlgHom.comp_apply,AlgHom.comp_apply,← h]
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (g a)
    rw [← hx]
    rfl
  · intro s R S _ _ _ _ p hp hz f
    let e := Ideal.quotientKerAlgEquivOfSurjective hp
    have hn : IsNilpotent (RingHom.ker p) := by
      refine ⟨2,?_⟩
      rw [pow_two,Ideal.zero_eq_bot]
      exact le_bot_iff.mp (Ideal.mul_le.mpr (fun x hx y hy => hz x y hx hy))
    obtain ⟨g,hg⟩ := s R _ hn (e.symm.toAlgHom.comp f)
    refine ⟨g,AlgHom.ext fun a => e.symm.injective ?_⟩
    rw [AlgHom.comp_apply,show e.symm (p (g a)) = Ideal.Quotient.mk _ (g a) from
      Ideal.quotientKerAlgEquivOfSurjective_symm_apply hp _]
    exact DFunLike.congr_fun hg a

section Matrix
variable {L V H : Type} [Field L] [AddCommGroup V] [Module L V] [Group H]
    (ρ : Action L H V)

/-- The unipotence test in any faithful linear realization in characteristic two. -/
theorem two_power_iff_nilpotent [CharP L 2] (hi : Function.Injective ρ) (g : H) :
    (∃ n : ℕ, g^(2^n : ℕ) = 1) ↔ IsNilpotent (ρ g - 1) := by
  have h1 : -(1 : Module.End L V) = 1 :=
    neg_eq_of_add_eq_zero_left (Vertex.twice (K := L) 1)
  rw [sub_eq_add_neg,h1]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨2^n,by rw [Vertex.diff_power,← map_pow,hn,map_one,Vertex.twice (K := L)]⟩
  · rintro ⟨n,hn⟩
    have he := pow_eq_zero_of_le (Nat.lt_two_pow_self (n := n)).le hn
    rw [Vertex.diff_power,← map_pow] at he
    exact ⟨n,hi (by rw [map_one]; exact add_right_cancel (he.trans (Vertex.twice (K := L) _).symm))⟩

end Matrix

variable {L : Type} [Field L] [Algebra K L]

/-- A concrete faithful finite-dimensional representation with regular
matrix coefficients on the geometric points. -/
theorem geometric_linear (G : AffineGroup K A) [Algebra.FiniteType K A]
    (L : Type) [Field L] [Algebra K L] :
    ∃ V : Submodule L (L ⊗[K] A), ∃ ρ : Action L (G.Point L) V,
      Module.Finite L V ∧ Function.Injective ρ ∧
      ∀ (φ : V →ₗ[L] L) (x : V), G.Regular (fun g => φ (ρ g x)) := by
  let : Algebra.FiniteType L (L ⊗[K] A) := Algebra.FiniteType.baseChange L
  obtain ⟨V,π,hv,hr,hi⟩ := (G.extendField L).finite_faithful
  let e := (G.restrictPoint L L).symm
  refine ⟨V,π.comp e.toMonoidHom,hv,hi.comp e.injective,fun φ x => ?_⟩
  obtain ⟨a,ha⟩ := hr φ x
  have h : (G.extendField L).Regular (fun g => φ (π g x)) :=
    ⟨1,fun _ => a,fun _ => 1,fun g => by simp only [Fin.sum_univ_one,one_mul,ha]⟩
  exact Regular.restrictPoint_symm L h

/-- Unipotence in some faithful regular linear realization. -/
def MatrixUnipotent (G : AffineGroup K A) (U : Subgroup (G.Point L)) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module L V) (ρ : Action L (G.Point L) V),
    Module.Finite L V ∧ Function.Injective ρ ∧
      (∀ (φ : V →ₗ[L] L) (x : V), G.Regular (fun g => φ (ρ g x))) ∧
      ∀ g ∈ U, IsNilpotent (ρ g - 1)

variable [CharP K 2] [Algebra.FiniteType K A]

theorem unipotent_iff_matrix (U : Subgroup (G.Point L)) :
    G.Unipotent U ↔ G.MatrixUnipotent U := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  constructor
  · intro h
    obtain ⟨V,ρ,hv,hi,hr⟩ := G.geometric_linear L
    exact ⟨V,inferInstance,inferInstance,ρ,hv,hi,hr,
      fun g hg => (two_power_iff_nilpotent ρ hi g).mp (h g hg)⟩
  · rintro ⟨V,_,_,ρ,_,hi,_,hu⟩ g hg
    exact (two_power_iff_nilpotent ρ hi g).mpr (hu g hg)

theorem reductive_iff_matrix (G : AffineGroup K A) :
    G.Reductive ↔ Algebra.FinitePresentation K A ∧ LiftsNilpotents K A ∧
      G.GeometricallyConnected ∧
      ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (U : Subgroup (G.Point L)),
        U.Normal → G.Closed (U : Set (G.Point L)) → G.Connected (U : Set (G.Point L)) →
        G.MatrixUnipotent U → U = ⊥ := by
  constructor
  · intro h
    exact ⟨Algebra.FinitePresentation.of_finiteType.mp inferInstance,
      G.smooth_iff_lifts_nilpotents.mp h.smooth,h.connected,fun L _ _ _ U hn hc he hu =>
        h.radical L U hn hc he ((unipotent_iff_matrix U).mpr hu)⟩
  · rintro ⟨_,s,hc,h⟩
    exact ⟨G.smooth_iff_lifts_nilpotents.mpr s,hc,fun L _ _ _ U hn hu he hm =>
      h L U hn hu he ((unipotent_iff_matrix U).mp hm)⟩

end
end CharTwo.AffineGroup
