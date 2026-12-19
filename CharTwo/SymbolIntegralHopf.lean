import CharTwo.SymbolIntegralModel
import CharTwo.SymbolFlag

/-!
# Joint integral coordinates for the regular actions

An integral coproduct expansion, an integral inverse, and Laurent
expansions on a common split torus suffice. Both left and right
regular actions then have finite expansions in the same integral
functions before and after reduction.
-/
namespace CharTwo.AffineGroup
open Symbol Symbol.Integral CharTwo.Lattice Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L B A ι : Type} [Field K] [AddCommGroup L]
  [CommRing B] [Algebra ℚ B] [CommRing A] [Algebra K A]
  {H : AffineGroup ℚ B} {G : AffineGroup K A} {r : ℕ}

theorem regular_right_expansion (G : AffineGroup K A) {a : A} {n : ℕ} {x y : Fin n → A}
    (h : G.Δ a = ∑ i, x i ⊗ₜ[K] y i) (g : G.Point K) :
    G.regularR g a = ∑ i, g.eval (y i) • x i := by
  change (G.generic * base A g).eval a = _
  rw [Point.mul_eval,h,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [productMap_apply_tmul,mul_comm,Algebra.smul_def]
  rfl

theorem regular_left_expansion (G : AffineGroup K A) {a : A} {n : ℕ} {x y : Fin n → A}
    (h : G.Δ a = ∑ i, x i ⊗ₜ[K] y i) (g : G.Point K) :
    G.regularL g a = ∑ i, g.eval (G.σ (x i)) • y i := by
  change ((base A g)⁻¹ * G.generic).eval a = _
  rw [← base_inv,Point.mul_eval,h,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [productMap_apply_tmul,Algebra.smul_def,← Point.inv_eval]
  rfl

/-- Data from the Hopf algebra of a common integral model and the map
to its split torus, given on finite sums of simple tensors and monomials. -/
structure IntegralHopf (D : Model K L B A ι) (T₀ : H.Torus r) (T : G.Torus r) : Prop where
  coproduct : ∀ a : L, ∃ (n : ℕ) (x y : Fin n → L),
    H.Δ (D.q a) = ∑ i, D.q (x i) ⊗ₜ[ℚ] D.q (y i) ∧
    G.Δ (D.red a) = ∑ i, D.red (x i) ⊗ₜ[K] D.red (y i)
  inverse : ∀ a : L, ∃ b : L, D.q b = H.σ (D.q a) ∧ D.red b = G.σ (D.red a)
  restrict : ∀ a : L, ∃ (S : Finset (Lattice r)) (c : Lattice r → ℤ),
    (∀ t, (T₀.τ t).eval (D.q a) = ∑ i ∈ S, (c i : ℚ) * (character i t : ℚ)) ∧
    (∀ t, (T.τ t).eval (D.red a) = ∑ i ∈ S, (c i : K) * (character i t : K))

/-- Matrix coefficients of an integral function under translation,
simultaneously on the two fibers. -/
def IntegralTranslation (D : Model K L B A ι)
    (ρ : Action ℚ (H.Point ℚ) B) (π : Action K (G.Point K) A) : Prop :=
  ∀ a : L, ∃ (n : ℕ) (x y : Fin n → L),
    (∀ g : H.Point ℚ, ρ g (D.q a) = ∑ i, g.eval (D.q (x i)) • D.q (y i)) ∧
    (∀ g : G.Point K, π g (D.red a) = ∑ i, g.eval (D.red (x i)) • D.red (y i))

namespace IntegralHopf
variable {D : Model K L B A ι} {T₀ : H.Torus r} {T : G.Torus r} (h : IntegralHopf D T₀ T)
include h

theorem right : IntegralTranslation D H.regularR G.regularR := by
  intro a
  obtain ⟨n,x,y,hq,hr⟩ := h.coproduct a
  exact ⟨n,y,x,H.regular_right_expansion hq,G.regular_right_expansion hr⟩

theorem left : IntegralTranslation D H.regularL G.regularL := by
  intro a
  obtain ⟨n,x,y,hq,hr⟩ := h.coproduct a
  choose z hz using fun i => h.inverse (x i)
  refine ⟨n,z,y,fun g => ?_,fun g => ?_⟩
  · rw [H.regular_left_expansion hq]
    exact Finset.sum_congr rfl fun i _ => by rw [(hz i).1]
  · rw [G.regular_left_expansion hr]
    exact Finset.sum_congr rfl fun i _ => by rw [(hz i).2]

theorem both (a : L) : ∃ (J : Type) (s : Finset J) (x y z : J → L),
    (∀ g u : H.Point ℚ, H.biaction (g,u) (D.q a) =
      ∑ j ∈ s, (g.eval (D.q (x j)) * u.eval (D.q (y j))) • D.q (z j)) ∧
    (∀ g u : G.Point K, G.biaction (g,u) (D.red a) =
      ∑ j ∈ s, (g.eval (D.red (x j)) * u.eval (D.red (y j))) • D.red (z j)) := by
  obtain ⟨n,x,y,hq,hr⟩ := h.right a
  choose m v w hv using fun i => h.left (y i)
  refine ⟨Σ i, Fin (m i),Finset.univ,fun j => v j.1 j.2,fun j => x j.1,
    fun j => w j.1 j.2,fun g u => ?_,fun g u => ?_⟩
  · rw [biaction_apply,hq,map_sum,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,(hv i).1,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul,mul_comm]
  · rw [biaction_apply,hr,map_sum,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,(hv i).2,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul,mul_comm]

end IntegralHopf
end
end CharTwo.AffineGroup
