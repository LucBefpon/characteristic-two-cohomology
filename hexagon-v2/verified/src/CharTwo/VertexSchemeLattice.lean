import CharTwo.VertexSchemeTorusPoints

/-!
# The full character lattice, including the functorial formulation

A character natural on commutative test algebras is represented by
its value at the universal point. A group-like Laurent polynomial
has just one nonzero term, with coefficient one. In characteristic two
this argument distinguishes all integral characters.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {r : ℕ}

structure NaturalCharacter (G : AffineGroup K A) where
  hom : ∀ (S : Type) [CommRing S] [Algebra K S], G.Point S →* Sˣ
  natural : ∀ {S R : Type} [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
      (e : S →ₐ[K] R) (x : G.Point S),
    hom R (Point.extend e x) = Units.map e.toRingHom.toMonoidHom (hom S x)

namespace NaturalCharacter
variable (χ : G.NaturalCharacter)

def coordinate : A := χ.hom A G.generic

theorem evaluate (x : G.Point S) : (χ.hom S x : S) = x.eval χ.coordinate :=
  congrArg Units.val (χ.natural x.eval G.generic)

theorem groupLike (hd : G.separating) : G.GroupLike χ.coordinate := by
  apply GroupLike.of_points hd
  · rw [←χ.evaluate,map_one,Units.val_one]
  intro x y
  rw [←χ.evaluate,←χ.evaluate,←χ.evaluate,map_mul,Units.val_mul]

end NaturalCharacter

def GroupLike.functorial {c : A} (h : G.GroupLike c) : G.NaturalCharacter where
  hom := h.character
  natural _ _ := Units.ext rfl

namespace Torus
variable (T : G.Torus r)

theorem chartPoint_one : T.chartPoint 1 = 1 := by
  apply Hull.point_inj T.τ.range
  rw [map_one]
  exact map_one T.τ

theorem chartPoint_mul (x y : TorusPoints K r) :
    T.chartPoint (x*y) = T.chartPoint x * T.chartPoint y := by
  apply Hull.point_inj T.τ.range
  rw [map_mul]
  exact map_mul T.τ x y

variable [Infinite K]

theorem characterCoord_injective : Function.Injective T.characterCoord := by
  intro a b h
  by_contra hne
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  apply ht
  apply Units.ext
  rw [←T.chartPoint_eval,←T.chartPoint_eval,h]

theorem groupLike_iff (c : Hull.Coord T.τ.range) :
    (Hull.scheme T.τ.range).GroupLike c ↔ ∃! a : Lattice r, T.characterCoord a = c := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := T.laurentMap_surjective c
    have hne : z.coeff.support.Nonempty := by
      by_contra he
      have h₁ := T.laurentMap_eval 1 z
      rw [hz,T.chartPoint_one,h.eval_one,Finset.not_nonempty_iff_eq_empty.mp he,
        Finset.sum_empty] at h₁
      exact one_ne_zero h₁
    obtain ⟨a,ha⟩ := hne
    have hac : T.characterCoord a = c := by
      apply T.coord_ext
      intro u
      have eq (t : TorusPoints K r) :
          ∑ i ∈ z.coeff.support, (character i t : K) • ((character i u : K) * z.coeff i) =
          ∑ i ∈ z.coeff.support, (character i t : K) • ((T.chartPoint u).eval c * z.coeff i) := by
        have hh := T.laurentMap_eval (t*u) z
        rw [hz,T.chartPoint_mul,h.eval_mul,←hz,T.laurentMap_eval t z,hz] at hh
        simp only [smul_eq_mul,character_mul,Units.val_mul,Finset.sum_mul,mul_assoc] at hh
        simp only [smul_eq_mul]
        exact hh.symm.trans (Finset.sum_congr rfl fun i _ => by rw [mul_comm (z.coeff i)])
      have he := coefficient_eq z.coeff.support
        (fun i => (character i u : K) * z.coeff i)
        (fun i => (T.chartPoint u).eval c * z.coeff i) eq a ha
      have h₁ := mul_right_cancel₀ (Finsupp.mem_support_iff.mp ha) he
      exact (T.chartPoint_eval u a).trans h₁
    exact ⟨a,hac,fun b hb => T.characterCoord_injective (hb.trans hac.symm)⟩
  rintro ⟨a,rfl,_⟩
  exact T.characterCoord_groupLike a

theorem natural_characters (χ : (Hull.scheme T.τ.range).NaturalCharacter) :
    ∃! a : Lattice r, ∀ (S : Type) [CommRing S] [Algebra K S] (x : (Hull.scheme T.τ.range).Point S),
      χ.hom S x = ∏ i, T.chartEquiv S x i ^ a i := by
  obtain ⟨a,ha,huniq⟩ := (T.groupLike_iff χ.coordinate).mp (χ.groupLike (Hull.separating _))
  refine ⟨a,fun S _ _ x => Units.ext ?_,fun b hb => huniq b ?_⟩
  · rw [χ.evaluate,←ha]
    exact T.chartOn_eval x a
  apply T.coord_ext
  intro t
  rw [T.chartOn_eval,←χ.evaluate,hb]
  rfl

end Torus
end
end CharTwo.AffineGroup
