import PhaseTwo.ManuscriptEarlySpecialCupMinor

/-! # Projection onto the height step would kill its own highest vector -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 100000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

variable (K) (n : ℕ) [CharP K 2] [IsAlgClosed K] [NeZero n]

/-- Equivariance of a linear map from the fourth cohomology to the ambient module. -/
def Intertwines (π : fourth K n →ₗ[K] Cup K n) : Prop :=
  ∀ (g : (group K n).Point K) (x y : fourth K n), (onCup K n).act g x.val = y.val →
    (onCup K n).act g (π x) = π y

/-- The inclusion of a height step in degree four has an equivariant retraction. -/
def Retracts (m : ℤ) : Prop :=
  ∃ π : fourth K n →ₗ[K] Cup K n, Intertwines K n π ∧
    (∀ x, π x ∈ fourth K n ⊓ (data K n).W (onCup K n).rep m) ∧
    ∀ x : fourth K n, x.val ∈ (data K n).W (onCup K n).rep m → π x = x.val

omit [IsAlgClosed K] in
theorem square_quadratic {f : N K n} (hf : f ∈ (group K n).coneDegree 2) :
    sq K n f ∈ fourth K n := by
  have h := square_degree (reductive K n) (q := 2) (f := f) hf
  rw [show (2 : ℕ) + 2 = 4 by decide] at h
  exact h

omit [IsAlgClosed K] [CharP K 2] in
theorem projected_polynomial {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module K V]
    [Module K W] (π : V →ₗ[K] W) (x y z : V) (t : K) :
    π (x + t • y + t^2 • z) = π x + t • π y + t^2 • π z := by
  rw [map_add,map_add,map_smul,map_smul]

namespace Corner
variable {n} (c : Corner n)

def v : fourth K n := ⟨sq K n (c.fromLeft K),square_quadratic K n (c.left_degree K)⟩
def w : fourth K n := ⟨sq K n (c.minor K),square_quadratic K n (c.minor_degree K)⟩
def r : fourth K n := ⟨sq K n (c.fromRight K),square_quadratic K n (c.right_degree K)⟩

theorem projection_left {π : fourth K n →ₗ[K] Cup K n} (hπ : Intertwines K n π)
    (hb : π (c.v K) ∈ (data K n).W (onCup K n).rep ((data K n).height c.weight)) :
    π (c.v K) = 0 := by
  have hw := torus_weight K n (c.left_torus K)
  have hi : π (c.v K) ∈ (data K n).weight (onCup K n).rep (c.weight + c.simple) := by
    intro g hg
    let t := (data K n).weights.χ (c.weight + c.simple) g
    have hs : (onCup K n).act g (c.v K).val = (t • c.v K).val :=
      ((onCup K n).act_rep g _).symm.trans (hw g hg)
    exact ((onCup K n).act_rep g _).trans ((hπ g (c.v K) (t • c.v K) hs).trans
      (π.map_smul t (c.v K)))
  by_contra hn
  have hh := (data K n).W_weight (onCup K n).rep hb hi hn
  rw [Flag.Data.height_add] at hh
  have hp : 0 < (data K n).height c.simple := strict_height K c.ab
  omega

theorem projection_minor {π : fourth K n →ₗ[K] Cup K n} (hπ : Intertwines K n π)
    (hb : π (c.v K) ∈ (data K n).W (onCup K n).rep ((data K n).height c.weight)) :
    π (c.w K) = 0 := by
  have h (t : K) : (onCup K n).act (trans K c.ab.ne' t) (π (c.v K)) =
      π (c.v K) + t • π (c.w K) + t^2 • π (c.r K) := by
    have hs := hπ (trans K c.ab.ne' t) (c.v K) (c.v K + t • c.w K + t^2 • c.r K)
      (c.lowering_cup K t)
    exact hs.trans (projected_polynomial K π (c.v K) (c.w K) (c.r K) t)
  have hd := linear_coefficient (parameter K c.ab.ne') (onCup K n) h
  exact hd.symm.trans ((congrArg ((onCup K n).deriv (parameter K c.ab.ne').vector)
    (c.projection_left K hπ hb)).trans (map_zero _))

theorem nonsplit : ¬ Retracts K n ((data K n).height c.weight) := by
  rintro ⟨π,hπ,hb,he⟩
  have hp := c.projection_minor K hπ (hb _).2
  rw [he (c.w K) (c.lift_level K).2.1] at hp
  exact c.lift_ne K hp

end Corner

end
end PhaseTwo.Manuscript.Special
