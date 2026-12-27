import PhaseTwo.RepDensity

/-!
# Extremal functions on an open cell

A dominant weight reversed by a normalizer is self-opposite. Its extremal
coefficient gives a highest line in the fixed ring, nonvanishing at the
chosen normalizer. The argument with the order of a section also handles
singular dominant weights.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Symbol CharTwo.Highest CharTwo.Vertex
open Frontier.Tate

theorem highest_normalizer_weight (red : G.Reductive) {μ : F.P} (hμ : d.Dominant μ)
    {n : G.Point K} {w : Module.End ℤ F.P} (hn : F.Implements n w)
    (hh : d.height (w μ) = d.height μ) : w μ = μ := by
  let p := d.orderSectionData red
  let a := principalMinor red F d μ hμ
  have ha : F.Minor μ a := principalMinor_spec red F d μ hμ
  have hw : a ∈ d.weights.eig G.regularL μ := by
    rintro _ ⟨t,rfl⟩
    change _ = F.T.χ μ (F.T.τ t) • a
    rw [F.T.χ_apply]
    exact principalMinor_left_torus red F d hμ t
  let b := G.regularL n a
  have hwb : b ∈ d.weights.eig G.regularL (w μ) := hn.weight hw
  have hb : b ∈ d.inducedSpace μ := d.inducedSpace_stable μ n _ (ha.induced p.separates)
  have h1 : G.regular b 1 ≠ 0 := by
    intro hz
    rw [G.regular_one] at hz
    have h := inducedSpace_eig_order p.big (p.parameters.contracts p.positive)
      hb hwb (act_ne G n ha.nonzero) (n := 1) (by rw [pow_one, G.mem_m]; exact hz)
    omega
  let f : d.nabla μ := ⟨G.regular b,d.mem_inducedSpace.mp hb⟩
  apply section_at_identity (d := d) (f := f) _ h1
  intro t ht
  apply Subtype.ext
  funext g
  change G.regular b (t⁻¹*g) = d.weights.χ (w μ) t • G.regular b g
  rw [← G.regular_left,hwb t ht,map_smul,Pi.smul_apply]

theorem dominant_reversed (red : G.Reductive) {μ : F.P} (hμ : d.Dominant μ)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hw : w μ = -μ) : μ ∈ d.Λ := by
  obtain ⟨m,_,hm⟩ := d.longest
  let p := d.orderSectionData red
  let v := d.w₀.toLinearMap * w.toLinearMap
  have he : v μ = -d.w₀ μ := by
    change d.w₀ (w μ) = _
    rw [hw,map_neg]
  have hh : d.height (v μ) = d.height μ := by
    rw [he,show d.height (-d.w₀ μ) = -d.height (d.w₀ μ) from neg_pair _ _,
      p.opposes.reverses p.representative,neg_neg]
  have hi : F.Implements (m * n) v := Implements.mul hm hn
  exact (d.mem_Λ _).mpr ⟨(highest_normalizer_weight red hμ hi hh).symm.trans he,hμ⟩

theorem fixed_coefficient (red : G.Reductive) {μ : F.P} (hμ : d.Dominant μ)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n⁻¹ = n) (hw : w μ = -μ) :
    ∃ a : fixedRing G.σ.toRingHom,
      (∀ u ∈ F.U, G.conjugation.act u a.val = a.val) ∧
      (∀ t, G.conjugation.act (F.T.τ t) a.val = (character μ t : K)^2 • a.val) ∧
      n.eval a.val ≠ 0 := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  have h := dominant_reversed red hμ hn hw
  let a := extremalCoeff red F d r μ hμ
  have ha : G.σ a = a := extremalCoeff_fixed_of_Γ red F d r h.1 hμ
  refine ⟨⟨a,ha⟩, fun _ hu => extremalCoeff_conjugation_upper red F d r hμ hu,?_,?_⟩
  · intro t
    change G.conjugation.act (F.T.τ t) a = (character μ t : K)^2 • a
    dsimp only [a]
    rw [extremalCoeff_conjugation_torus,← ((d.mem_Λ _).mp h).1,character_add,Units.val_mul,sq]
  · apply extremal_nonzero red r (⟨μ,h⟩ : d.Λ)
    intro t
    obtain ⟨u,hu,he⟩ := hn t
    refine ⟨u,by rw [hi] at hu ⊢; exact hu,?_⟩
    change character μ u = (character μ t)⁻¹
    rw [← he,LinearEquiv.coe_coe,hw,character_neg]


end PhaseTwo.Rep
