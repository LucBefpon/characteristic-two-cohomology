import PhaseTwo.ManuscriptEarlyLocalMotion

/-! # The logarithmic derivative completes the chart's tangent map -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Slice
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep Germ Stabilization CharTwo.Local.Pairs MvPolynomial

variable {W J : Type} [AddCommGroup W] [Module K W] [Fintype J]
  [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {y : G.lie}
  {hy : G.rsq y = 0} {P : Law K W J}

variable {n : ℕ} (b : Module.Basis (Fin n) K (orbitImage y))
local notation "Nι" => Fin n
local notation "o" => O K (Slots Nι J)
local notation "Rloc" => RingAt (o)
local notation "q" => Germ.eval (o)
local notation "T" => total Nι P.D
local notation "δ" => Germ.differential (o) (T)
local notation "ρ" => rename (z (I := Nι) (J := J)) (R := K)

variable [IsAlgClosed K] (s : Data hy P)

include b in
theorem chart (red : G.Reductive) :
    ∃ f : G.Q →ₐ[K] (Rloc), (q).comp f = G.model.atVector y ∧
      (∀ a, f (G.polyD.d a) = (δ).d (f a)) ∧
      ∀ a : tangentSpace (o), (tangent (o) a).val.comp (G.vector f) =
        (linear s (coords b P a)).val.lin := by
  obtain ⟨g,hg,hv⟩ := motion (P := P) b red hy
  let p := extend s n
  have hp : (q).comp p = G.model.atVector y := extend_point s
  refine ⟨Gauge.onQ (δ) g p,(Gauge.onQ_point _ g _ (residue_d P n) hg p).trans hp,
    Gauge.onQ_chain _ g p (extend_chain s),fun a => ?_⟩
  have h₀ : (q).toLinearMap.comp (G.vector p) = y.val.lin := by
    rw [← Gauge.vector_after,hp,Gauge.vector_at]
  obtain ⟨hu,hw⟩ := hv a
  rw [Gauge.onQ_vector,Gauge.variation _ g _ _ (residue_d P n) hg _
    (adSection hy (coords b P a).1) y hu h₀,hw,adSection_ad]
  have he := extend_deriv b s a
  change _ + (tangent (o) a).val.comp (G.vector (extend s n)) + _ = _
  rw [he,add_assoc]
  rfl

end Slice

end
end PhaseTwo.Manuscript.Local
