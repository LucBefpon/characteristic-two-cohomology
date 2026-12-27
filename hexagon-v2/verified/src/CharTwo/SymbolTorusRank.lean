import CharTwo.SymbolRootGeneration
import CharTwo.LocalToralBasis

/-!
# Tangents of arbitrary torus cocharacters

The unit line in any cocharacter gives a first-order tangent to the
torus in the actual group. Differentiating a cocharacter basis gives
a basis of its Lie algebra, including for central tori.
-/
namespace CharTwo.AffineGroup
open Symbol.RationalPath CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

theorem HasVelocity.exists_of_first (f : K → G.Point K)
    (h : ∀ a : A, ∃ c : K, Symbol.RationalPath.First (fun t => (f t).eval a) (G.ε a) c) :
    ∃ v : G.lie, HasVelocity f v := by
  choose c hc using h
  let D : A →ₗ[K] K := {
    toFun := c
    map_add' := by
      intro a b
      apply (hc (a+b)).unique
      simp only [map_add]
      exact (hc a).add (hc b)
    map_smul' := by
      intro x a
      apply (hc (x • a)).unique
      simp only [map_smul,smul_eq_mul,RingHom.id_apply]
      simpa only [mul_zero,add_zero] using (First.constant x).mul (hc a) }
  refine ⟨⟨Dual.ofLin G D,?_⟩,hc⟩
  intro a b
  change c (a*b) = G.ε a * c b + G.ε b * c a
  apply (hc (a*b)).unique
  simp only [map_mul]
  exact (hc a).mul (hc b)

namespace Torus
variable {r : ℕ} (T : G.Torus r)

theorem cocharacter_velocity (y : Lattice r) :
    ∃ v : G.lie, HasVelocity (fun t => T.τ (cocharacter y (unitLine 1 t))) v := by
  apply HasVelocity.exists_of_first
  intro a
  obtain ⟨S,c,h⟩ := T.regular a
  have he := h 1
  simp only [map_one,Point.one_eval,Algebra.algebraMap_self_apply,character_one,
    Units.val_one,mul_one] at he
  rw [he]
  simp only [h,character_pair]
  suffices Symbol.RationalPath.First (fun t : K => ∑ i ∈ S, c i * ((unitLine 1 t ^ Lattice.pair i y : Kˣ) : K))
      (∑ i ∈ S, c i) (∑ i ∈ S, c i * (Lattice.pair i y : K)) by exact ⟨_,this⟩
  clear h he
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact First.constant _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hi' := (First.constant (c i)).mul (unitLine_power (Lattice.pair i y))
    simp only [mul_one,mul_zero,add_zero] at hi'
    exact hi'.add ih

def cocharacterTangent (y : Lattice r) : G.lie := (T.cocharacter_velocity y).choose

theorem cocharacter_frame {I : Type} [Fintype I] (B : Module.Basis I ℤ (Lattice r)) :
    T.ToralFrame B (fun i => T.cocharacterTangent (B i)) :=
  ⟨fun i => (T.cocharacter_velocity (B i)).choose_spec.toral,
    fun i => (T.cocharacter_velocity (B i)).choose_spec.pairing⟩

theorem lie_rank : Module.finrank K (subgroupLie T.τ.range) = r := by
  let b := Pi.basisFun ℤ (Fin r)
  have h := T.cocharacter_frame b
  rw [← h.span,finrank_span_eq_card h.indep,Fintype.card_fin]

end Torus
end
end CharTwo.AffineGroup
