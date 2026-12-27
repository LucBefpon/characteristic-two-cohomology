import PhaseTwo.ManuscriptEarlySpecialProjection
import PhaseTwo.ManuscriptEarlySpecialType

/-! # Example 11.4. No equivariant splitting of the height filtration -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

theorem corner_weight (h : 3 ≤ n) :
    (corner h).weight = (simply K n).omega ⟨1,by omega⟩ +
      (simply K n).omega ⟨n-2,by omega⟩ := by
  let c := corner h
  have ha : first n 1 = letter c.a := by simpa only [show c.a.val = 0 from rfl,
    first_zero,zero_add] using first_succ c.a
  have hb : first n 2 = letter c.a + letter c.b := by
    simpa only [show c.b.val = 1 from rfl,ha] using first_succ c.b
  have hi : first n n = first n (n-1) + letter c.i := by
    simpa only [show c.i.val = n-1 from rfl,Nat.sub_add_cancel (show 1 ≤ n by omega)]
      using first_succ c.i
  have hj : (0 : Lattice n) = first n (n-1) + letter c.i + letter c.j := by
    simpa only [show c.j.val = n from rfl,first_full,hi] using first_succ c.j
  change (letter c.a + letter c.b) - (letter c.i + letter c.j) =
    first n 2 + first n (n-2+1)
  rw [show n-2+1 = n-1 by omega,hb]
  have he : first n (n-1) = -(letter c.i + letter c.j) :=
    eq_neg_iff_add_eq_zero.mpr (by rw [← add_assoc,← hj])
  rw [he,sub_eq_add_neg]

theorem corner_simple (h : 3 ≤ n) :
    (corner h).simple = (type K n).simple ⟨0,by omega⟩ := rfl

/-- The square embedding, the lowering relation and the obstructed retraction,
all for the actual fourth cohomology in the cup model. -/
theorem example11_4 (h : 4 ≤ n+1) :
    let c := corner (show 3 ≤ n by omega)
    let μ := (simply K n).omega ⟨1,by omega⟩ + (simply K n).omega ⟨n-2,by omega⟩
    let α := (type K n).simple ⟨0,by omega⟩
    let V := onCup K n
    let d := data K n
    let x := sq K n (c.fromLeft K)
    let y := sq K n (c.minor K)
    Function.Injective (sq K n) ∧
    (∀ f ∈ (group K n).coneDegree 2, sq K n f ∈ fourth K n) ∧
    (∀ g f, V.act g (sq K n f) = sq K n ((onN K n).act g f)) ∧
    (∀ f, (group K n).evalH (Untwist.val (sq K n f)) = f^2) ∧
    x ∈ fourth K n ∧ y ∈ fourth K n ∧ y ≠ 0 ∧
    d.weights.Highest V.rep.onPoints μ y ∧ x ∈ d.weight V.rep (μ + α) ∧
    tangent K n (parameter K c.ab.ne').vector = Matrix.single c.b c.a 1 ∧
    V.deriv (parameter K c.ab.ne').vector x = y ∧
    y ∈ d.W V.rep (d.height μ) ∧ y ∉ d.W V.rep (d.height μ - 1) ∧
    ¬ Retracts K n (d.height μ) := by
  dsimp only
  have h' : 3 ≤ n := by omega
  let c := corner h'
  rw [← corner_weight K h',← corner_simple K h']
  exact ⟨square_injective (reductive K n),fun _ hf => square_quadratic K n hf,
    square_act (reductive K n),square_eval (reductive K n),(c.v K).property,(c.w K).property,
    c.lift_ne K,c.highest K,torus_weight K n (c.left_torus K),parameter_matrix K c.ab.ne',
    c.lowering_lie K,(c.lift_level K).2.1,(c.lift_level K).2.2,c.nonsplit K⟩

end
end PhaseTwo.Manuscript.Special
