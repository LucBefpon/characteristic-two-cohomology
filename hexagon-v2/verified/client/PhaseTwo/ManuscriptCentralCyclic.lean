import PhaseTwo.ManuscriptCentralRepresent
import PhaseTwo.ManuscriptSquares

/-!
# The cyclic subgroup test for the necessary direction of Corollary 10.5

The reduced hull of the powers suffices. Commutation on the powers
extends to this hull by tensor coefficients, also with a nonreduced
parameter algebra.
-/
namespace PhaseTwo.ManuscriptCentral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

open Algebra.TensorProduct
variable (L : Subgroup (G.Point K))

theorem hull_ext {s t : R ⊗[K] Hull.Coord L}
    (h : ∀ (y : G.Point K) (hy : y ∈ L),
      specialize R (Hull.member L hy) s = specialize R (Hull.member L hy) t) : s = t := by
  apply slice_ext
  intro u
  obtain ⟨a,ha⟩ := Hull.onto L (slice u s - slice u t)
  rw [←sub_eq_zero,←ha,Hull.zero_iff]
  intro y hy
  have he := congrArg u (h y hy)
  rw [specialize_apply,specialize_apply,slice_exchange,slice_exchange] at he
  change (Hull.member L hy).eval (Hull.π L a) = 0
  rw [ha,map_sub,sub_eq_zero]
  exact he

theorem commutes_hull (x : G.Point R)
    (hx : ∀ y ∈ L, base R y * x = x * base R y) (v : (Hull.scheme L).Point R) :
    (Hull.incl L).point v * x = x * (Hull.incl L).point v := by
  let y : G.Point (R ⊗[K] Hull.Coord L) := ⟨includeRight.comp (Hull.π L)⟩
  let z : G.Point (R ⊗[K] Hull.Coord L) := Point.extend includeLeft x
  have hy (w : (Hull.scheme L).Point R) :
      Point.extend (productMap (AlgHom.id K R) w.eval) y = (Hull.incl L).point w :=
    Point.ext (AlgHom.ext fun a => product_right _ _ (Hull.π L a))
  have hz (w : (Hull.scheme L).Point R) :
      Point.extend (productMap (AlgHom.id K R) w.eval) z = x :=
    Point.ext (AlgHom.ext fun a => product_left _ _ (x.eval a))
  have he : y * z = z * y := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply hull_ext L
    intro g hg
    let w := base R (Hull.member L hg)
    have h : Point.extend (productMap (AlgHom.id K R) w.eval) (y*z) =
        Point.extend (productMap (AlgHom.id K R) w.eval) (z*y) := by
      rw [map_mul,map_mul,hy,hz]
      exact hx g hg
    exact congrArg (fun p => p.eval a) h
  have h := congrArg (Point.extend (productMap (AlgHom.id K R) v.eval)) he
  rwa [map_mul,map_mul,hy,hz] at h

theorem cyclic (n : G.Point K) (x : G.Point R) :
    x ∈ points (Hull.incl (Subgroup.zpowers n)) R ↔ x * base R n = base R n * x := by
  constructor
  · intro h
    have he := h R (AlgHom.id K R) (base R (Hull.member (Subgroup.zpowers n)
      (Subgroup.mem_zpowers n)))
    exact he.symm
  intro h S _ _ f y
  apply commutes_hull
  intro b hb
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  have he := congrArg (Point.extend f) h.symm
  rw [map_mul,map_mul,extend_base] at he
  have hs : Commute (base S n) (Point.extend f x) := he
  exact (congrArg (fun z => z * Point.extend f x) (map_zpow (Point.extend (Algebra.ofId K S)) n m)).trans
    ((hs.zpow_left m).eq.trans (congrArg (fun z => Point.extend f x * z)
      (map_zpow (Point.extend (Algebra.ofId K S)) n m).symm))

/-- Centralizer smoothness is tested on all closed subgroup schemes. -/
def AllSmooth (G : AffineGroup K A) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra K B] (H : AffineGroup K B) (π : H.Hom G),
    π.ClosedImmersion → (equations π).scheme.Smooth

variable [CharP K 2] [Algebra.FiniteType K A]

theorem cyclic_stabilizer (s : G.Smooth) (n : G.Point K) (hn : n^2 = 1) :
    equations (Hull.incl (Subgroup.zpowers n)) =
      (G.involutionAction s).schemeStabilizer (involutionEval n hn) := by
  apply SubgroupEquations.ext
  refine le_antisymm (SubgroupEquations.contained_iff.mp ?_) (SubgroupEquations.contained_iff.mp ?_)
  · intro R _ _ x hx
    exact (cyclic n x).mpr (mul_inv_eq_iff_eq_mul.mp ((involution_stabilizer_test n hn s x).mp hx))
  intro R _ _ x hx
  exact (involution_stabilizer_test n hn s x).mpr (mul_inv_eq_iff_eq_mul.mpr ((cyclic n x).mp hx))

theorem necessary [IsAlgClosed K] (red : G.Reductive) {F : G.Flag} (d : F.Data)
    (h : AllSmooth G) : d.f = 0 := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨hn,_,_,_,hg,_⟩ := (d.degrees red).both r (r.negative red)
  apply hg.smooth.mp
  rw [←cyclic_stabilizer]
  exact h _ _ (Hull.incl (Subgroup.zpowers r.n)) (Hull.onto (Subgroup.zpowers r.n))

end
end PhaseTwo.ManuscriptCentral
