import PhaseTwo.ManuscriptEmbeddingCanonical
import CharTwo.BarJacobsonExtend
import CharTwo.VertexFLocalization

/-!
# The trace, translations and infinitesimal action on the function field
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsDomain R] [Algebra R E] [IsFractionRing R E] [IsScalarTower K R E]

omit [IsDomain R] in
theorem translate_inj (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra R E] [IsFractionRing R E]
    [Algebra K E] [IsScalarTower K R E] (g : G.Point K) :
    Function.Injective ((IsScalarTower.toAlgHom K R E).comp (X.act g)) := by
  apply Function.Injective.comp (IsFractionRing.injective R E)
  have h : Function.LeftInverse (X.act g⁻¹) (X.act g) :=
    fun x => by simpa only [inv_inv] using Canonical.act_inv_apply X g⁻¹ x
  exact h.injective

def translate (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra R E] [IsFractionRing R E]
    [Algebra K E] [IsScalarTower K R E] (g : G.Point K) : E →ₐ[K] E :=
  IsFractionRing.liftAlgHom (translate_inj X E g)

omit [IsDomain R] in
theorem translate_base (g : G.Point K) (x : R) :
    translate X E g (algebraMap R E x) = algebraMap R E (X.act g x) := by
  exact IsFractionRing.lift_algebraMap (K := E)
    (g := ((IsScalarTower.toAlgHom K R E).comp (X.act g)).toRingHom) (translate_inj X E g) x

omit [IsScalarTower K R E] in
theorem fractions : Fractions (algebraMap R E) := by
  refine ⟨IsFractionRing.injective R E,fun x => ?_⟩
  obtain ⟨a,s,hs,hx⟩ := Jacobson.clear_square R x
  exact ⟨s^2,a,isUnit_iff_ne_zero.mpr (Jacobson.denominator_ne_zero E hs),(mul_comm ..).trans hx⟩

structure Extension (C : R →+ R) (D : E →+ E) : Prop where
  linear : FLinear 1 D
  base : ∀ x, D (algebraMap R E x) = algebraMap R E (C x)

variable {D : E →+ E}

omit [IsScalarTower K R E] in
theorem extend (h : FLinear 1 C) : ∃ D : E →+ E, Extension C D := by
  obtain ⟨D,hd,he⟩ := h.extend (fractions (R := R) (E := E))
  exact ⟨D,hd,he⟩

omit [IsScalarTower K R E] [IsDomain R] [IsFractionRing R E] in
theorem Extension.sectionMap (h : Extension C D) (z : R) :
    Extension (sectionMap C z) (sectionMap D (algebraMap R E z)) := by
  refine ⟨section_linear h.linear _,fun x => ?_⟩
  change D (algebraMap R E z * algebraMap R E x) = algebraMap R E (C (z*x))
  rw [←map_mul,h.base]

omit [IsScalarTower K R E] [IsDomain R] [IsFractionRing R E] in
theorem Extension.clear (h : Extension C D) {a b : R} {x : E}
    (hx : x * algebraMap R E (b^2) = algebraMap R E a) :
    algebraMap R E b * D x = algebraMap R E (C a) := by
  rw [←h.linear.square,←map_pow,mul_comm,hx,h.base]

theorem Extension.commutes (h : Extension C D) (g : G.Point K)
    (hc : ∀ x, X.act g (C x) = C (X.act g x)) (x : E) :
    translate X E g (D x) = D (translate X E g x) := by
  obtain ⟨a,b,hb,hx⟩ := Jacobson.clear_square R x
  have hh := congrArg (translate X E g) hx
  rw [map_mul,translate_base,translate_base,map_pow] at hh
  apply mul_left_cancel₀ (show translate X E g (algebraMap R E b) ≠ 0 by
    exact (map_ne_zero _).mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hb))
  rw [←map_mul,h.clear hx,translate_base,translate_base,h.clear hh,hc]

variable [CharP R 2]

def diff (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra R E] [IsFractionRing R E]
    (w : G.lie) : E →+ E :=
  Jacobson.extend E (X.rep.action w.val).toAddMonoidHom (X.lie_product w)

omit [IsScalarTower K R E] [Algebra K E] in
theorem diff_base (w : G.lie) (x : R) :
    diff X E w (algebraMap R E x) = algebraMap R E (X.rep.action w.val x) :=
  Jacobson.extend_map E (X.rep.action w.val).toAddMonoidHom (X.lie_product w) x

omit [IsScalarTower K R E] [Algebra K E] in
theorem diff_clear (w : G.lie) {a b : R} {x : E}
    (hx : x * algebraMap R E (b^2) = algebraMap R E a) :
    diff X E w x * algebraMap R E (b^2) = algebraMap R E (X.rep.action w.val a) :=
  Jacobson.extend_scales E (X.rep.action w.val).toAddMonoidHom (X.lie_product w) x a b hx

omit [IsScalarTower K R E] [Algebra K E] in
theorem diff_leibniz (w : G.lie) : Jacobson.Leibniz (diff X E w) :=
  Jacobson.extend_leibniz E (X.rep.action w.val).toAddMonoidHom (X.lie_product w)

end
end PhaseTwo.ManuscriptEmbedding
