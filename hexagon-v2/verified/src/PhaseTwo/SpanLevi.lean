import PhaseTwo.SpanSupport

/-! # Reduction of the tangent estimate to active factors -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}


theorem Cuts.central_exp (h : Cuts d W π) (red : G.Reductive) (hs : Stable G W)
    (hx : x.val ∈ W) :
    (expPoint red x).val ∈ (subtorus F.T h.surj).central ⊤ := by
  rw [Torus.central_top]
  obtain ⟨c,_,hc⟩ := integration_arc red x
  have he : c.specialize 1 = (expPoint red x).val := by
    have h₁ : scale x 1 = x := Subtype.ext (one_smul K x.val)
    rw [hc,line,h₁]
  refine subset_neutral ?_ (arc_connected c) ⟨0,c.specialize_zero⟩ (show
    (expPoint red x).val ∈ Set.range c.specialize from ⟨1,he⟩)
  rintro _ ⟨t,rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨u,rfl⟩
  rw [hc,line]
  let y := scale x t
  let g := (subtorus F.T h.surj).τ u
  have ht : tr y g = y := Subtype.ext (h.fixed hs (W.smul_mem t hx) u)
  have hc' : (expPoint red (tr y g)).val = g * (expPoint red y).val * g⁻¹ :=
    expPoint_equivariant red g y
  rw [ht] at hc'
  exact mul_inv_eq_iff_eq_mul.mp hc'.symm

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem lift_of_subgroup {n : G.Point K} (hn : n^2 = 1) {H : Subgroup (G.Point K)}
    (hh : ∀ g : G.Point K, g*n*g⁻¹ ∈ H) {v : G.lie} (hv : v ∈ groupTangent n) :
    ∃ u ∈ involutionTangent (Hull.scheme H), (Hull.incl H).tangent u = v := by
  have hm : v ∈ subgroupLie H := by
    intro f hf
    apply hv
    rintro _ ⟨g,rfl⟩
    exact hf _ (hh g)
  obtain ⟨u,hu⟩ := (Hull.tangent H).ge hm
  refine ⟨u,?_,hu⟩
  intro b hb
  obtain ⟨f,rfl⟩ := Hull.onto H b
  change ((Hull.incl H).tangent u).val.lin f = 0
  rw [hu]
  apply hv
  rintro _ ⟨g,rfl⟩
  let y := Hull.member H (hh g)
  have he : (Hull.incl H).point y = g*n*g⁻¹ := Hull.incl_member _ _
  have h₂ : y^2 = 1 := by
    apply Hull.point_inj H
    rw [map_pow,map_one,he]
    change (MulAut.conj g n)^2 = 1
    rw [← map_pow,hn,map_one]
  change (g*n*g⁻¹).eval f = 0
  rw [← he,Hom.point_eval]
  exact hb y h₂

theorem Cuts.lift (h : Cuts d (orbitSpan x.val) π) (red : G.Reductive)
    {v : G.lie} (hv : v ∈ groupTangent (expPoint red x).val) :
    let H := (subtorus F.T h.surj).central ⊤
    ∃ u ∈ involutionTangent (Hull.scheme H), (Hull.incl H).tangent u = v := by
  apply lift_of_subgroup (expPoint red x).property _ hv
  intro g
  rw [← expPoint_equivariant red g x]
  exact h.central_exp red (orbit_stable x.val) (orbit_stable x.val g (orbit_mem _))

theorem support_bound (red : G.Reductive) (d : F.Data) (x : Null G) (hs : Stable G W)
    (h : ∀ b ∈ d.roots, Supported d (orbitSpan x.val) b → Active F W b) :
    groupTangent (expPoint red x).val ≤ W := by
  obtain ⟨s,π,c⟩ := exists_cut red d (orbit_stable x.val)
  let H := (subtorus F.T c.surj).central ⊤
  let L := Hull.scheme H
  let ι := Hull.incl H
  let U := W.comap ι.tangent
  have hu : Stable L U := by
    intro y z hz
    change ι.tangent (localAd y z) ∈ W
    rw [Hom.adjoint_map]
    exact hs _ hz
  have redL := central_reductive red d c.surj
  let := redL.domain
  let ht : F.T.τ.range ≤ H := torus_subcentral F.T c.surj
  let T := Hull.torus H F.T ht
  have hmax : T.Maximal := inherited_maximal red d ht
  obtain ⟨P,N,hP,hN,he,hpos⟩ := inherited_chamber redL T hmax (inherited_regular red d ht)
  let J : L.Flag := ⟨F.rank,T,hmax,P,N,hP,hN,he⟩
  obtain ⟨b⟩ := J.data_exists redL
  obtain ⟨rank,hd⟩ := root_structure K L redL J b
  have hw {a : F.P} (ha : a ≠ 0) {u : L.lie} (hv : T.Weight a u) : u ∈ U := by
    by_cases hz : u = 0
    · rw [hz]; exact U.zero_mem
    obtain ⟨hr,hπ⟩ := (subcentral_weights red d c.surj a).mp ⟨ha,u,hz,hv⟩
    have ha' : Active F W a := by
      rcases (d.mem_signedRoots a).mp hr with hp|hn
      · exact h _ hp (c.supported a hp hπ)
      have hneg := h _ hn (c.supported _ hn (by rw [map_neg,hπ,neg_zero]))
      simpa only [neg_neg] using (Active.neg_iff hs hn).mpr hneg
    exact ha'.mem red d ha ((Hull.torus_weight H F.T ht).mp hv)
  have hr : RootVectors (rank.rootGroups hd) U := by
    intro a ha
    have hn := ((b.positive a).mp ha).1
    let r := (rank.rootGroups hd).root a ha
    exact ⟨hw hn r.plus.vector_weight,hw (neg_ne_zero.mpr hn) r.minus.vector_weight⟩
  intro v hv
  obtain ⟨u,hu',rfl⟩ := c.lift red hv
  exact hr.contains hu redL (rank.spaces hd) hu'

end
end PhaseTwo.Span
