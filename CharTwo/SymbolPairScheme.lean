import CharTwo.SymbolPairFiltered
import CharTwo.SymbolSchemePairs

/-!
# The pair comparison on subgroup schemes and all test algebras

The lattice comparison pulls back actual Laurent monomials. An explicit
isomorphism of torus functors realizes the integral formula on each
test ring, including rings with nilpotents.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

variable {M : Subgroup (G.Point K)} {N : Subgroup (H.Point K)}
    {R : Type} [CommRing R] [Algebra K R]

def onHull (f : G.Hom H) (h : ∀ g ∈ M, f.point g ∈ N) :
    (Hull.scheme M).Hom (Hull.scheme N) where
  pull := Ideal.Quotient.liftₐ (Hull.ideal N) ((Hull.π M).comp f.pull) fun a ha =>
    (Hull.zero_iff M _).mpr fun g hg => ha _ (h g hg)
  product := by
    intro S _ _ x y
    apply Hull.point_inj N
    rw [map_mul]
    change f.point ((Hull.incl M).point (x*y)) =
      f.point ((Hull.incl M).point x) * f.point ((Hull.incl M).point y)
    rw [map_mul,map_mul]

variable (h : ∀ g, i.hom.point g ∈ N ↔ g ∈ M)

def hull : (Hull.scheme M).Isomorphism (Hull.scheme N) where
  hom := onHull i.hom (fun g hg => (h g).mpr hg)
  inv := onHull i.inv (fun g hg => (h _).mp (by rw [i.hom_point];exact hg))
  left := by
    apply Hom.ext
    apply AlgHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Hull.onto M a
    exact congrArg (Hull.π M) (i.coordinates.apply_symm_apply a)
  right := by
    apply Hom.ext
    apply AlgHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Hull.onto N a
    exact congrArg (Hull.π N) (i.coordinates.symm_apply_apply a)

theorem hull_point (x : (Hull.scheme M).Point R) :
    (Hull.incl N).point ((i.hull h).hom.point x) =
      i.hom.point ((Hull.incl M).point x) := rfl

include h in
theorem hull_range (x : G.Point R) :
    i.hom.point x ∈ ((Hull.incl N).point (R := R)).range ↔
      x ∈ ((Hull.incl M).point (R := R)).range := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨(i.hull h).inv.point y,?_⟩
    change i.inv.point ((Hull.incl N).point y) = x
    rw [hy,i.inv_point]
  rintro ⟨x,rfl⟩
  exact ⟨_,i.hull_point h x⟩

namespace Alignment

variable {i} {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)

abbrev torusScheme := i.hull c.torus
abbrev positiveScheme := i.hull c.positive
abbrev negativeScheme := i.hull c.negative

theorem character_pull (a : J.P) :
    c.torusScheme.hom.pull (J.T.characterCoord a) = F.T.characterCoord (c.e a) := by
  apply F.T.coord_ext
  intro v
  have he : c.torusScheme.hom.point (F.T.chartPoint v) =
      J.T.chartPoint (pullPoints K c.e.toLinearMap v) :=
    Hull.point_inj J.T.τ.range (c.pull v)
  rw [← Hom.point_eval,he,J.T.chartPoint_eval,F.T.chartPoint_eval,c.character_eq]

variable [Infinite K]

def torusChange (R : Type) [CommRing R] [Algebra K R] :
    (Fin F.rank → Rˣ) ≃* (Fin J.rank → Rˣ) :=
  ((F.T.chartEquiv R).symm.trans (c.torusScheme.points R)).trans (J.T.chartEquiv R)

theorem test_character (v : Fin F.rank → Rˣ) (a : J.P) :
    ∏ j, (c.torusChange R v) j ^ a j = ∏ k, v k ^ (c.e a) k := by
  apply Units.ext
  let x := (F.T.chartEquiv R).symm v
  have hx : F.T.chartOn R x = v := (F.T.chartEquiv R).apply_symm_apply v
  change ((∏ j, J.T.chartOn R (c.torusScheme.hom.point x) j ^ a j : Rˣ) : R) = _
  rw [← J.T.chartOn_eval,Hom.point_eval,c.character_pull,F.T.chartOn_eval,hx]

theorem test_torus (v : Fin F.rank → Rˣ) :
    J.T.splitMap.hom R (c.torusChange R v) = i.hom.point (F.T.splitMap.hom R v) := by
  let y := c.torusScheme.hom.point ((F.T.chartEquiv R).symm v)
  change (Hull.incl J.T.τ.range).point ((J.T.chartEquiv R).symm (J.T.chartEquiv R y)) =
    (Hull.incl J.T.τ.range).point y
  rw [MulEquiv.symm_apply_apply]

theorem test_cocharacter (y : J.Y) (z : Rˣ) :
    c.torusChange R (fun k => z ^ c.co y k) = fun j => z ^ y j := by
  funext j
  rw [← Torus.chartIndex_eval (c.torusChange R (fun k => z ^ c.co y k)) j,c.test_character]
  have hp : Lattice.pair (c.e (Torus.chartIndex j)) (c.co y) = y j := by
    rw [c.pair,←pair_unit y j]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [←hp]
  simp only [Lattice.pair,←zpow_mul,mul_comm (c.co y _)]
  induction (Finset.univ : Finset (Fin F.rank)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,zpow_zero]
  | insert i P hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,ih,zpow_add]

include c in
theorem test_torus_range (x : G.Point R) :
    i.hom.point x ∈ (J.T.splitMap.hom R).range ↔ x ∈ (F.T.splitMap.hom R).range := by
  rw [J.T.splitMap_range,F.T.splitMap_range]
  exact i.hull_range c.torus x

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
