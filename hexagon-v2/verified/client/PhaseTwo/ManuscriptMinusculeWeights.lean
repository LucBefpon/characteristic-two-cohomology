import PhaseTwo.ManuscriptEarlyElevenNormalized
import CharTwo.ExampleSpinMinuscule
import CharTwo.HighestCoefficients

/-!
# Root strings on the minuscule induced module
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem bounds (hs : d.Signed) (hm : IsMinuscule d lam)
    (hμ : μ ∈ weylOrbit d lam) (ha : a ∈ d.roots) :
    -1 ≤ pair μ (d.coroot a) ∧ pair μ (d.coroot a) ≤ 1 := by
  obtain ⟨w,hw,rfl⟩ := (mem_weylOrbit_iff d).mp hμ
  obtain ⟨b,hb,he|he⟩ := reflections_coroot_pair d hs hw a ha
  · rw [he]
    have := hm b hb
    omega
  rw [he]
  have := hm b hb
  omega

theorem orbit (red : G.Reductive) (hm : IsMinuscule d lam)
    (hx : x ∈ d.inducedSpace lam) (hw : x ∈ d.weights.eig G.regularL μ) (hne : x ≠ 0) :
    μ ∈ weylOrbit d lam := by
  let v : ↥(d.nabla lam) := ⟨G.regular x,d.mem_inducedSpace.mp hx⟩
  have hv : v ∈ weightSpace d lam μ := by
    intro t ht
    apply Subtype.ext
    funext g
    change G.regular x (t⁻¹ * g) = d.weights.χ μ t • G.regular x g
    rw [← G.regular_left,hw t ht,map_smul,Pi.smul_apply]
  have hn : v ≠ 0 := by
    intro h
    apply hne
    apply Induced.regular_inj (G.separating_of_smooth red.smooth)
    rw [map_zero]
    exact congrArg Subtype.val h
  exact minuscule_weight_mem_weylOrbit d red (IsMinuscule.noSmallerDominant d red hm) hv hn

theorem weight_bounds (red : G.Reductive) (hm : IsMinuscule d lam)
    (hx : x ∈ d.inducedSpace lam) (hw : x ∈ d.weights.eig G.regularL μ)
    (hne : x ≠ 0) (ha : a ∈ d.roots) :
    -1 ≤ pair μ (d.coroot a) ∧ pair μ (d.coroot a) ≤ 1 :=
  bounds (d.index_geometry red).1.signed hm (orbit red hm hx hw hne) ha

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem dominant (hm : IsMinuscule d lam) : d.Dominant lam :=
  fun a ha => by have := hm a ha; omega

end
end PhaseTwo.ManuscriptMinuscule
