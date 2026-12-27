import PhaseTwo.ManuscriptPicardFlagField
import PhaseTwo.ManuscriptPicardDense

/-!
# Testing the geometric Springer fibre on a dense class

A dense class supplies a generic point by conjugating with the
universal group element. After a common extension of fields,
any other generic point is a conjugate of the same element.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T S D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {j : H.Hom G} {i : N.Hom G} {p : ℕ}

namespace Incidence

open CharTwo.Symbol.Jets

def Dense (p : ℕ) (x : G.Point L) : Prop :=
  ∀ Z : Set (G.Point L), G.Closed Z → (∀ g : G.Point L, g*x*g⁻¹ ∈ Z) →
    ∀ y : G.Point L, Power p y → y ∈ Z

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [IsAlgClosed L]

theorem ideal_of_closed_points {a : A}
    (h : ∀ x : G.Point L, Power p x → x.eval a = 0) : a ∈ ideal p G := by
  have hnil : IsNilpotent (up (K := K) L (restrict p G a)) := by
    apply (Vertex.vanishes_iff_radical L ⊥ _).mp
    intro g _
    exact h _ (point_power (Scalar.restrict L g))
  let := coord_reduced p G
  obtain ⟨n,hn⟩ := hnil
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsNilpotent.eq_zero
  exact ⟨n,up_injective (K := K) L (by rw [map_pow,map_zero]; exact hn)⟩

theorem Dense.generic {x : G.Point L} (h : Dense p x) (hs : SmoothConnected G) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (f : L →ₐ[K] E) (g : G.Point E),
      GenericAt p (g * Point.extend f x * g⁻¹) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (hs.extend L).domain p
  let D := L ⊗[K] A
  let E := FractionRing D
  let q := IsScalarTower.toAlgHom K D E
  let m : L →ₐ[K] D := includeLeft
  let b : G.Point D := ⟨includeRight⟩
  let y := b * Point.extend m x * b⁻¹
  have he (g : G.Point L) : Point.extend ((Scalar.extend L g.eval).restrictScalars K) y =
      g * x * g⁻¹ := by
    let r := (Scalar.extend L g.eval).restrictScalars K
    have h₁ : Point.extend r b = g := Point.ext (AlgHom.ext (Scalar.extend_one L g.eval))
    have h₂ : Point.extend r (Point.extend m x) = x :=
      Point.ext (AlgHom.ext fun a => ((Scalar.extend L g.eval).commutes (x.eval a)).trans
        (Algebra.algebraMap_self_apply _))
    unfold y
    rw [map_mul,map_mul,map_inv,h₁,h₂]
  refine ⟨E,_,_,q.comp m,Point.extend q b,?_⟩
  have hq : Point.extend q y = Point.extend q b * Point.extend (q.comp m) x * (Point.extend q b)⁻¹ := by
    unfold y
    rw [map_mul,map_mul,map_inv,Point.extend_extend]
  rw [← hq]
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hz' : y.eval a = 0 := IsFractionRing.injective D E (hz.trans (map_zero _).symm)
  apply ha
  refine ideal_of_closed_points (L := L) (h _ (level a 0) ?_)
  intro g
  change (g*x*g⁻¹).eval a = 0
  rw [← he,Point.extend_eval,hz',map_zero]

omit [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [IsAlgClosed L] in
theorem generic_injective {x : G.Point L} (h : GenericAt p x) (hx : On p x) :
    Function.Injective (toPoint hx) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) b
  rw [toPoint_eval] at hb
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  by_contra hn
  exact (h a hn).ne_zero hb

theorem Dense.geometric {x : G.Point L} (h : Dense p x) (hx : Power p x)
    (hs : SmoothConnected G) (hi : i.ClosedImmersion) (hj : j.ClosedImmersion)
    (hd : Standard i j (Point.extend (constant K L) x)) : Geometric p i j := by
  obtain ⟨E,_,_,f,g,hg⟩ := h.generic hs
  have hk := ((hx.extend f).conjugate g).on
  let := Function.Injective.isDomain _ (generic_injective hg hk)
  intro M _ _ _ y hy hn
  obtain ⟨W,_,_,a,b,he⟩ := joint (generic_injective hg hk) (generic_injective hn hy.on)
  have he' : Point.extend a (g * Point.extend f x * g⁻¹) = Point.extend b y := by
    apply Point.ext
    apply AlgHom.ext
    intro z
    have ht := he (restrict p G z)
    rw [toPoint_eval,toPoint_eval] at ht
    exact ht
  apply Fibre.reflect b hj
  rw [← he',map_mul,map_mul,map_inv,Point.extend_extend]
  exact (hd.change hi hj _).conjugate _

end Incidence

end PhaseTwo.ManuscriptPicard.Unipotent
