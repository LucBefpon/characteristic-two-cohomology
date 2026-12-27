import PhaseTwo.ManuscriptEarlyStabilizerN
import PhaseTwo.ACGenerators

/-! # Positive cascade parameters over arbitrary test algebras -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.PhaseTwo.AC
variable [IsAlgClosed K] (r : d.CascadeParameters)

def upper (c : ↥d.cascade → R) : G.Point R :=
  (d.order.map fun i => rootElement (r.root i).plus (c i)).prod

theorem upper_map {S : Type} [CommRing S] [Algebra K S] (φ : R →ₐ[K] S)
    (c : ↥d.cascade → R) :
    Point.extend φ (upper r c) = upper r (fun i => φ (c i)) := by
  unfold upper
  rw [map_list_prod,List.map_map]
  simp only [Function.comp_def,rootElement_map]

theorem upper_zero : upper r (0 : ↥d.cascade → R) = 1 := by
  have he : upper r (0 : ↥d.cascade → K) = 1 := by
    simp [upper,rootElement_k,Parameter.zero]
  have h := congrArg (Point.extend (Algebra.ofId K R)) he
  simp only [upper_map,Pi.zero_apply,map_zero,map_one] at h
  exact h

theorem test_points {ι : Type} [Fintype ι] {x y : G.Point (MvPolynomial ι K)}
    (h : ∀ v : ι → K, Point.extend (MvPolynomial.aeval v) x =
      Point.extend (MvPolynomial.aeval v) y) : x = y := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [← sub_eq_zero]
  apply Highest.mvPolynomial_eq_zero_of_aeval
  intro v
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun g : G.Point K => g.eval a) (h v)

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem upper_add_field (c b : ↥d.cascade → K) :
    upper r (c+b) = upper r c * upper r b := by
  obtain ⟨p,hs,he⟩ := r.extend red
  simp only [upper,rootElement_k,Pi.add_apply,Parameter.add,← he]
  exact OrderedProduct.mul (d.ordered_nodup d.ordered)
    (fun i j hij => (hs.support.strong p).pp i j hij (b i) (c j))

theorem upper_add (c b : ↥d.cascade → R) :
    upper r (c+b) = upper r c * upper r b := by
  let I := ↥d.cascade ⊕ ↥d.cascade
  let X (i : ↥d.cascade) : MvPolynomial I K := MvPolynomial.X (Sum.inl i)
  let Y (i : ↥d.cascade) : MvPolynomial I K := MvPolynomial.X (Sum.inr i)
  have he : upper r (X+Y) = upper r X * upper r Y := by
    apply test_points
    intro v
    simp only [map_mul,upper_map,Pi.add_apply,map_add]
    exact upper_add_field r red _ _
  have h := congrArg (Point.extend (MvPolynomial.aeval (Sum.elim c b))) he
  simp only [map_mul,upper_map,Pi.add_apply,map_add,X,Y,MvPolynomial.aeval_X,
    Sum.elim_inl,Sum.elim_inr] at h
  exact h

theorem upper_rising (c : ↥d.cascade → R) :
    upper r c ∈ points (F.T.rising d.twiceRho) R := by
  obtain ⟨p,hs,he⟩ := r.extend red
  rw [points,Hull.points]
  intro a ha
  let X (i : ↥d.cascade) : MvPolynomial (↥d.cascade) K := MvPolynomial.X i
  have h : (upper r X).eval a = 0 := by
    apply Highest.mvPolynomial_eq_zero_of_aeval
    intro v
    change (Point.extend (MvPolynomial.aeval v) (upper r X)).eval a = 0
    apply ha
    rw [upper_map]
    refine Subgroup.list_prod_mem _ (fun y hy => ?_)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    rw [rootElement_k]
    exact ((r.root i).plus.contracted _ (hs.support.positive i.val
      (d.recursion.subset i.property)) _).rising
  have hi := congrArg (MvPolynomial.aeval c) h
  rw [map_zero] at hi
  change (Point.extend (MvPolynomial.aeval c) (upper r X)).eval a = 0 at hi
  simpa only [upper_map,X,MvPolynomial.aeval_X] using hi

end
end PhaseTwo.Manuscript.Stabilizer
