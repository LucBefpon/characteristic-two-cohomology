import PhaseTwo.ManuscriptEarlyClassTrace
import CharTwo.SymbolBiOrderHighest
import CharTwo.HighestCoefficients
import CharTwo.VertexSchemeFlags

/-! # The top diagonal coefficient of a costandard module -/

namespace PhaseTwo.Manuscript.ClassFunctions
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.Highest
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    {a b : F.P}

theorem top_eval {x : d.nabla a} (hx : x ∈ d.weight (d.costandard red a) b)
    (hb : d.height a ≤ d.height b) (hn : x ≠ 0) : x.val 1 ≠ 0 := by
  let q := d.orderSectionData red
  let y := Induced.coordinate q.separates d.weights a x
  have hy : G.regular y = x.val := Induced.regular_coordinate _ _ _ _
  have hm : y ∈ d.inducedSpace a := d.mem_inducedSpace.mpr (hy.symm ▸ x.property)
  have hne : y ≠ 0 := fun h => hn (Subtype.ext (by rw [← hy,h,map_zero]; rfl))
  have hwt : x ∈ d.weights.eig (inducedAct d.weights a) b := by
    change x ∈ d.weights.eig (d.costandard red a).onPoints b at hx
    rwa [costandard,Induced.onPoints] at hx
  have hw : y ∈ d.weights.eig G.regularL b := by
    intro t ht
    apply q.big.regular_injective
    funext g
    rw [G.regular_left,map_smul,hy]
    exact congrArg (fun z : d.nabla a => z.val g) ((d.weights.mem_eig _).mp hwt t ht)
  intro hz
  rw [← hy,G.regular_one] at hz
  have h := inducedSpace_eig_order q.big (q.parameters.contracts q.positive) hm hw hne
    (n := 1) (by rw [pow_one,G.mem_m];exact hz)
  omega

theorem proj_off {a b : F.P} (x : d.nabla a) (hb : d.height a ≤ d.height b) (hne : b ≠ a) :
    (d.split (d.costandard red a)).proj b x = 0 := by
  by_contra hn
  have hw := (d.split (d.costandard red a)).weight_proj b x
  have he := top_eval red hw hb hn
  generalize (d.split (d.costandard red a)).proj b x = y at hw he
  rw [costandard,Induced.onPoints] at hw
  exact hne (section_at_identity hw he)

include red in
theorem normalized (ha : d.Dominant a) :
    ∃ x : d.nabla a, x ∈ d.weight (d.costandard red a) a ∧ x.val 1 = 1 := by
  let z := principalMinor red F d a ha
  have hz : F.Minor a z := principalMinor_spec red F d a ha
  let x : d.nabla a := ⟨G.regular z,
    d.mem_inducedSpace.mp (hz.induced (G.separating_of_smooth red.smooth))⟩
  refine ⟨x,?_,hz.norm⟩
  change x ∈ d.weights.eig (d.costandard red a).onPoints a
  rw [costandard,Induced.onPoints]
  rintro _ ⟨t,rfl⟩
  apply Subtype.ext
  funext g
  change G.regular z ((F.T.τ t)⁻¹*g) = F.T.χ a (F.T.τ t) • G.regular z g
  rw [← G.regular_left,F.T.χ_apply,principalMinor_left_torus red F d ha,map_smul,Pi.smul_apply]

theorem top_line {x : d.nabla a} (hx : x ∈ d.weight (d.costandard red a) a) (hne : x.val 1 = 1)
    {y : d.nabla a} (hy : y ∈ d.weight (d.costandard red a) a) : y = y.val 1 • x := by
  by_contra hn
  have h := top_eval red (Submodule.sub_mem _ hy (Submodule.smul_mem _ (y.val 1) hx))
    le_rfl (sub_ne_zero.mpr hn)
  apply h
  change y.val 1 - y.val 1 * x.val 1 = 0
  rw [hne,mul_one,sub_self]

theorem top_coeff [Fintype ι] (ha : d.Dominant a) (e : Module.Basis ι K (d.nabla a)) :
    coeffs (d.costandard red a) e d a = 1 := by
  obtain ⟨x,hx,h1⟩ := normalized red ha
  let P := (d.split (d.costandard red a)).proj a
  let L := ((LinearMap.proj (R := K) (φ := fun _ : G.Point K => K) 1).comp
    (d.nabla a).subtype).comp P
  have he : L x = 1 := by
    change (P x).val 1 = 1
    rw [show P x = x from (d.split _).proj_same hx,h1]
  rw [coeffs_apply,← he]
  conv_rhs => rw [← e.sum_repr x,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : P (e i) = L (e i) • x :=
    top_line red hx h1 ((d.split _).weight_proj _ _)
  change e.coord i (P (e i)) = _
  rw [hp,map_smul,map_smul]
  exact mul_comm _ _

end
end PhaseTwo.Manuscript.ClassFunctions
