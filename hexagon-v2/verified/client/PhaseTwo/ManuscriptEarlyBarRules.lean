import CharTwo.ExampleG2SL4Lie

/-! # The restricted relations on vectors and the critical pairs of length three -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

variable {V : Type} [AddCommGroup V] [Module K V] (L : W →ₗ[K] Module.End K V)

def Swap (x y : W) (u : V) : Prop :=
  L x (L y u) = L y (L x u) + L (P.bracket x y) u

def Square (x : W) (u : V) : Prop :=
  L x (L x u) = L (P.rsq x) u

theorem swap_symm {x y : W} {u : V} (h : Swap P L x y u) : Swap P L y x u := by
  unfold Swap at *
  rw [h,P.bracket_comm y x,add_assoc,CharTwo.twice K,add_zero]

theorem swap_self (x : W) (u : V) : Swap P L x x u := by
  simp only [Swap,P.bracket_self,map_zero,LinearMap.zero_apply,add_zero]

theorem swap_left (y : W) (u : V) (h : ∀ i, Swap P L (e i) y u) :
    ∀ x, Swap P L x y u := by
  intro x
  have hx : x ∈ Submodule.span K (Set.range e) := by rw [e.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => simp only [Swap,map_zero,LinearMap.zero_apply,add_zero]
  | add a b _ _ ha hb =>
    unfold Swap at *
    simp only [map_add,LinearMap.add_apply,ha,hb]
    abel
  | smul c a _ ha =>
    unfold Swap at *
    simp only [map_smul,LinearMap.smul_apply,ha,smul_add]

theorem swap_all (u : V) (h : ∀ i j, j < i → Swap P L (e i) (e j) u) :
    ∀ x y, Swap P L x y u := by
  intro x y
  refine swap_left P e L y u ?_ x
  intro i
  refine swap_symm P L (swap_left P e L (e i) u ?_ y)
  intro j
  rcases lt_trichotomy i j with lt|eq|gt
  · exact h j i lt
  · rw [eq]; exact swap_self _ _ _ _
  · exact swap_symm P L (h i j gt)

theorem square_overlap_self {v : V} (h : ∀ x y, Swap P L x y v) (y : W)
    (hy : Square P L y v) : Square P L y (L y v) := by
  unfold Square at *
  have a := h (P.rsq y) y
  unfold Swap at a
  rw [P.ad_rsq,P.bracket_self,map_zero,map_zero,LinearMap.zero_apply,add_zero] at a
  rw [hy,a]

theorem square_overlap {v : V} (h : ∀ x y, Swap P L x y v) (y z : W)
    (hy : Square P L y v) (hz : Swap P L y z (L y v)) : Square P L y (L z v) := by
  have h₁ := h y z
  have h₂ := h y (P.bracket y z)
  have h₃ := h (P.rsq y) z
  unfold Swap at h₁ h₂ h₃ hz
  unfold Square at hy ⊢
  rw [h₁,map_add,hz,hy,h₂,h₃,P.ad_rsq,← add_assoc,add_assoc (L z _),CharTwo.twice K,add_zero]

theorem swap_overlap_self {v : V} (h : ∀ x y, Swap P L x y v) (x y : W)
    (hy : Square P L y v) (hx : Square P L y (L x v)) : Swap P L x y (L y v) := by
  have h₁ := h x y
  have h₂ := h y (P.bracket x y)
  have h₃ := h x (P.rsq y)
  unfold Swap at h₁ h₂ h₃ ⊢
  unfold Square at hy hx
  rw [hy,h₁,map_add,hx,h₂,h₃,P.bracket_comm x (P.rsq y),P.ad_rsq,P.bracket_comm y x,
    add_assoc,add_comm _ (L (P.bracket x y) (L y v)),← add_assoc (L (P.bracket x y) _),
    CharTwo.twice K,zero_add]

theorem swap_overlap {v : V} (h : ∀ x y, Swap P L x y v) (x y z : W)
    (hx : Swap P L x z (L y v)) (hy : Swap P L y z (L x v)) : Swap P L x y (L z v) := by
  have hj : P.bracket (P.bracket x y) z =
      P.bracket (P.bracket x z) y + P.bracket x (P.bracket y z) := by
    rw [P.bracket_comm (P.bracket x y) z,P.bracket_comm (P.bracket x z) y,P.bracket_comm x z,add_comm]
    exact ((module_add_eq_zero (K := K)).mp (P.jacobi x y z)).symm
  have h₁ := h y z
  have h₂ := h x y
  have h₃ := h x z
  have h₄ := h (P.bracket x z) y
  have h₅ := h x (P.bracket y z)
  have h₆ := h (P.bracket x y) z
  unfold Swap at h₁ h₂ h₃ h₄ h₅ h₆ hx hy ⊢
  rw [h₁,map_add,hx,h₂,map_add,h₄,h₅,h₃,map_add,hy,h₆,hj,map_add,LinearMap.add_apply]
  abel

end
end PhaseTwo.Manuscript.Bar
