import TFBridgeTorus
import TFBridgeLine
import SpinCanonical

/-!
# One chart in every identified spin presentation

Transport the actual direct torus through the Clifford comparison.
The same change of presentation preserves the projection and the marked
axis. In the chosen coordinates the preimage of +2eₖ is -eₖ.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open Clifford
open Direct (multiplier exponents)
open _root_.PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (tuple)
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} {alt : Bool} {R : Type} [CommRing R]

theorem exponent_injective (k : Fin n) : Function.Injective (exponents k) := by
  intro x y h
  have e := congrArg (fun v : Fin n → ℤ => ∑ i, v i) h
  simp only [exponents,Direct.sum_replace] at e
  funext i
  by_cases hi : i = k
  · subst i; omega
  have he := congrFun h i
  simpa only [exponents,ite_eq_right hi] using he

theorem exponent_axis (k : Fin n) :
    exponents k (-unitVector k) = fun i => if i = k then 2 else 0 := by
  funext i
  have h : ∑ j, (-unitVector k) j = (-1 : ℤ) := by
    simp [unitVector,Pi.single_apply]
  rw [exponents,h]
  by_cases e : i = k
  · subst i; simp [unitVector]
  simp [e,unitVector]

theorem negative_tuple (k : Fin n) (u : Rˣ) :
    (fun i => u ^ (-unitVector k) i) = tuple k u⁻¹ := by
  funext i
  by_cases h : i = k
  · subst i; simp [unitVector,tuple]
  simp [unitVector,h,tuple]

theorem projected_axis (k i : Fin n) (b : Bool) (u : Rˣ) :
    (if b then (multiplier k (fun j => u ^ (-unitVector k) j) i)⁻¹
      else multiplier k (fun j => u ^ (-unitVector k) j) i) = squareWeight k i b u := by
  rw [Direct.cocharacter_map,exponent_axis]
  by_cases h : i = k
  · simp only [ite_eq_left h,squareWeight]
    rfl
  simp [h,squareWeight]

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {π : G.Hom (special K n alt)} {a : Axis π}

/-- The torus transported by the supplied identification, with the full
projected weight system and the exact scalar on square-one units. -/
theorem marked_torus (e : Identification a) (k : Fin n) (he : alt = true → 2 ≤ n) :
    ∃ T : G.Torus n, T.Maximal ∧
      (∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin n → Sˣ) i b,
        (toMatrix (π.point (T.splitMap.hom S t))).mulVec (slot S alt i b) =
          (if b then (multiplier k t i)⁻¹ else multiplier k t i).val • slot S alt i b) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (u : Sˣ) (hu : u.val^2 = 1),
        T.splitMap.hom S (tuple k u) = a.point u.val hu := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  obtain ⟨T,hT,ht⟩ := direct_torus K k he
  let i := Direct.comparison K hn he
  let U := (i.compare e).moveTorus T
  have hK (t) : (i.change e).point (T.splitMap.hom K t) = U.τ t := by
    rw [T.splitMap_ground]; rfl
  have hS (S : Type) [CommRing S] [Algebra K S] (t : Fin n → Sˣ) :
      U.splitMap.hom S t = (i.change e).point (T.splitMap.hom S t) :=
    (_root_.PhaseTwo.Rep.torus_lift_eval T.splitMap hK t).symm
  refine ⟨U,(i.compare e).move_maximal hT,?_,?_⟩
  · intro S _ _ t j b
    have ep : π.point (U.splitMap.hom S t) = (Direct.π K n alt).point (T.splitMap.hom S t) := by
      rw [hS]
      exact congrArg (fun p : (Direct.group K n alt).Hom (special K n alt) =>
        p.point (T.splitMap.hom S t)) (i.change_action e)
    rw [ep]
    exact diagonal_action ht t j b
  intro S _ _ u hu
  rw [hS,diagonal_mark ht hn he u hu]
  exact i.change_axis e hu

/-- The chart supplies the positive doubled coordinate, including the sign
convention on e and f, both the marking and a primitive dual character. -/
theorem marked_coordinate (e : Identification a) (k : Fin n) (he : alt = true → 2 ≤ n) :
    ∃ T : G.Torus n, T.Maximal ∧
      (∀ t, Diagonal (π.point (T.τ t))) ∧
      (∀ (S : Type) [CommRing S] [Algebra K S] (u : Sˣ) i b,
        (toMatrix (π.point (T.splitMap.hom S (fun j => u ^ (-unitVector k) j)))).mulVec
          (slot S alt i b) = (squareWeight k i b u).val • slot S alt i b) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (u : Sˣ) (hu : u.val^2 = 1),
        T.splitMap.hom S (fun j => u ^ (-unitVector k) j) = a.point u.val hu := by
  obtain ⟨T,hT,ht,hm⟩ := marked_torus e k he
  refine ⟨T,hT,?_,?_,?_⟩
  · intro t i b
    have h := ht K t i b
    rw [T.splitMap_ground] at h
    exact ⟨_,h⟩
  · intro S _ _ u i b
    rw [ht,projected_axis]
  intro S _ _ u hu
  have hi : u⁻¹ = u := inv_eq_of_mul_eq_one_right (Units.ext (show u.val*u.val = 1 by rwa [← sq]))
  rw [negative_tuple,hi,hm S u hu]

#print axioms exponent_injective
#print axioms exponent_axis
#print axioms projected_axis
#print axioms marked_torus
#print axioms marked_coordinate
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
