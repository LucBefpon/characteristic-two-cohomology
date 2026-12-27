import PhaseTwo.CoverNoFinite
import CharTwo.CentralProduct

/-!
# Connected reduced common cover

Take the identity component of the reduced fibre product. The component
projects onto each reductive factor since the geometric point group has
no proper finite-index subgroup. Joint injectivity holds on all test rings.
-/
namespace PhaseTwo.Cover
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open _root_.PhaseTwo.DerivedCover
open scoped TensorProduct commutatorElement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C} {W : AffineGroup K D}
    {π : Y.Hom G} {ρ : Z.Hom G} {p : W.Hom Y} {q : W.Hom Z}

def equal (s t : W.Hom G) : Subgroup (W.Point K) where
  carrier := {x | s.point x = t.point x}
  one_mem' := (map_one _).trans (map_one _).symm
  mul_mem' {x y} hx hy := (map_mul _ x y).trans
    ((congrArg₂ (· * ·) hx hy).trans (map_mul _ x y).symm)
  inv_mem' {x} hx := (map_inv _ x).trans ((congrArg Inv.inv hx).trans (map_inv _ x).symm)

theorem closed_equal (s t : W.Hom G) : W.Closed (equal s t : Set (W.Point K)) := by
  intro x hx
  obtain ⟨a,ha⟩ : ∃ a : A, x.eval (s.pull a) ≠ x.eval (t.pull a) := by
    by_contra! h
    exact hx (Point.ext (AlgHom.ext h))
  refine ⟨fun z => z.eval (s.pull a - t.pull a),
    ⟨1,fun _ => s.pull a - t.pull a,fun _ => 1,by simp⟩,?_,?_⟩
  · simp only [map_sub]
    exact sub_ne_zero.mpr ha
  intro y hy
  simp only [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun z : G.Point K => z.eval a)
    (show s.point y = t.point y from hy))

abbrev pairs (π : Y.Hom G) (ρ : Z.Hom G) :=
  equal (π.comp (fstHom Y Z)) (ρ.comp (sndHom Y Z))

abbrev component (π : Y.Hom G) (ρ : Z.Hom G) := neutral (pairs π ρ)

abbrev left (π : Y.Hom G) (ρ : Z.Hom G) :=
  (fstHom Y Z).comp (Hull.incl (component π ρ))

abbrev right (π : Y.Hom G) (ρ : Z.Hom G) :=
  (sndHom Y Z).comp (Hull.incl (component π ρ))

theorem square (π : Y.Hom G) (ρ : Z.Hom G) :
    π.comp (left π ρ) = ρ.comp (right π ρ) := by
  apply Hom.ext
  apply AlgHom.ext
  intro a
  let H := component π ρ
  change Hull.π H ((fstHom Y Z).pull (π.pull a)) = Hull.π H ((sndHom Y Z).pull (ρ.pull a))
  rw [← sub_eq_zero,← map_sub,Hull.zero_iff]
  intro x hx
  have h : π.point ((fstHom Y Z).point x) = ρ.point ((sndHom Y Z).point x) :=
    neutral_le (pairs π ρ) hx
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun z : G.Point K => z.eval a) h)

theorem joint (π : Y.Hom G) (ρ : Z.Hom G)
    {R : Type} [CommRing R] [Algebra K R]
    {x y : (Hull.scheme (component π ρ)).Point R}
    (h : (left π ρ).point x = (left π ρ).point y)
    (k : (right π ρ).point x = (right π ρ).point y) : x = y := by
  apply Hull.point_inj
  apply ((prodCoordinates Y Z).points R).injective
  exact Prod.ext h k

theorem exists_pair (x : Y.Point K) (y : Z.Point K) (h : π.point x = ρ.point y) :
    ∃ t ∈ pairs π ρ, (fstHom Y Z).point t = x ∧ (sndHom Y Z).point t = y := by
  obtain ⟨t,ht⟩ := ((prodCoordinates Y Z).points K).surjective (x,y)
  have hx : (fstHom Y Z).point t = x := congrArg Prod.fst ht
  have hy : (sndHom Y Z).point t = y := congrArg Prod.snd ht
  refine ⟨t,?_,hx,hy⟩
  change π.point ((fstHom Y Z).point t) = ρ.point ((sndHom Y Z).point t)
  rw [hx,hy,h]

attribute [local instance] tensor_finiteType
variable [Algebra.FiniteType K B] [Algebra.FiniteType K C] [CharP K 2] [IsAlgClosed K]

theorem left_surjective (hy : Y.Reductive) (hρ : CentralIsogeny ρ) :
    Function.Surjective ((left π ρ).point (R := K)) := by
  apply neutral_surjective hy _ (closed_equal _ _)
  intro x
  obtain ⟨y,h⟩ := hρ.point_surjective (π.point x)
  obtain ⟨t,ht,hx,_⟩ := exists_pair _ _ h.symm
  exact ⟨t,ht,hx⟩

theorem right_surjective (hz : Z.Reductive) (hπ : CentralIsogeny π) :
    Function.Surjective ((right π ρ).point (R := K)) := by
  apply neutral_surjective hz _ (closed_equal _ _)
  intro y
  obtain ⟨x,h⟩ := hπ.point_surjective (ρ.point y)
  obtain ⟨t,ht,_,hy⟩ := exists_pair _ _ h
  exact ⟨t,ht,hy⟩

end
end PhaseTwo.Cover
