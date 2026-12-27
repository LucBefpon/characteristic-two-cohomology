import PhaseTwo.ManuscriptLateDerivedTorus

/-! # Corollary 12.5, inherited chamber of the commutator subgroup

Height factors through the image of restriction to the simple coroots.
A regular direction for the restricted weights picks the same positive
roots, and each root line comes from an actual root subgroup inside
the commutator group.
-/
namespace PhaseTwo.ManuscriptLate.Classical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Residual PhaseTwo.Rep
open CharTwo.Vertex CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {L : AffineGroup K B} {ι : L.Hom G}
    {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {r : ℕ} {T : L.Torus r} {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
    [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

namespace Placement
variable (p : Placement d ι T ρ)
include p

theorem same_pair (red : G.Reductive) {a b : F.P} (h : ρ a = ρ b)
    {c : F.P} (hc : c ∈ d.roots) :
    Lattice.pair a (d.coroot c) = Lattice.pair b (d.coroot c) := by
  have h₁ := weight_free red d ((p.kernel (a-b)).mp (by rw [map_sub,h,sub_self])) _ hc
  have h₂ := weight_free red d ((p.kernel (b-a)).mp (by rw [map_sub,h,sub_self])) _ hc
  rw [sub_pair] at h₁ h₂
  omega

theorem reflects_sum (red : G.Reductive) (a : F.P) (ha : a ∈ d.roots) (b : F.P)
    (hb : b ∈ d.roots) (c : F.P) (hc : c ∈ d.roots) (h : ρ b + ρ c = ρ a) : b+c = a := by
  apply d.coroots_central_ext
  · exact fun _ hj => p.same_pair red (by rw [map_add,h]) hj
  intro j
  rw [add_pair,d.central_root _ hb,d.central_root _ hc,d.central_root _ ha,zero_add]

theorem injective (red : G.Reductive) (a : F.P) (ha : a ∈ d.roots) (b : F.P)
    (hb : b ∈ d.roots) (h : ρ a = ρ b) : a = b := by
  apply d.coroots_central_ext
  · exact fun _ hj => p.same_pair red h hj
  exact fun j => by rw [d.central_root _ ha,d.central_root _ hb]

theorem direction (red : G.Reductive) : ∃ η : CharTwo.Lattice r, ∀ a,
    Lattice.pair (ρ a) η = d.height a := by
  obtain ⟨s,hs⟩ := ρ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr p.onto)
  refine ⟨dualMap s d.twiceRho,fun a => ?_⟩
  rw [dual_pair]
  change d.height (s (ρ a)) = d.height a
  rw [height_sum,height_sum]
  exact Finset.sum_congr rfl fun _ hc => p.same_pair red (LinearMap.congr_fun hs _) hc

theorem signed (red : G.Reductive) {b : CharTwo.Lattice r} (hb : b ≠ 0)
    {v : L.lie} (hv : v ≠ 0) (hw : T.Weight b v) :
    ∃ a ∈ d.signedRoots, ρ a = b := by
  have hne : ι.tangent v ≠ 0 := fun h => hv (ι.inj_tangent p.closed (h.trans (map_zero _).symm))
  obtain ⟨a,ha⟩ : ∃ a, d.weightProj a (ι.tangent v) ≠ 0 := by
    by_contra! he
    exact hne (d.weightProj_induction ⊥ (fun i => he i))
  have he := proj_restrict d p.onto (p.placed.weight_at hw p.onto) ha
  exact ⟨a,(d.signed_roots red a).mpr ⟨fun h => hb (he.symm.trans (h ▸ map_zero ρ)),_,
    ha,d.weightProj_weight a (ι.tangent v)⟩,he⟩

theorem regular (red : G.Reductive) {η : CharTwo.Lattice r}
    (hη : ∀ a, Lattice.pair (ρ a) η = d.height a) : T.RegularLine η := by
  intro b hb v hv hw
  obtain ⟨a,ha,rfl⟩ := p.signed red hb hv hw
  obtain ⟨hne,_,hu,hu'⟩ := (d.signed_roots red a).mp ha
  rw [hη]
  exact regular_line (root_structure K G red F d).1.support _ hne _ hu hu'

theorem root (red : G.Reductive) {a : F.P} (ha : a ∈ d.roots) :
    ∃ y : L.lie, y ≠ 0 ∧ T.Weight (ρ a) y := by
  obtain ⟨_,v,_,hv,hw⟩ := (d.positive a).mp ha
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let q := rank.rootGroups hd
  have hu : v ∈ subgroupLie (ι.point (R := K)).range := by
    obtain ⟨c,rfl⟩ := (show q.RootSpaces from rank.spaces hd).plus _ ha v hw
    exact (subgroupLie _).smul_mem c ((q.root a ha).plus.vector_in
      (fun t => by rw [p.image]; exact (root_mem _ ha t).1))
  obtain ⟨y,rfl⟩ := CharTwo.AstraSprint.Levi.tangent_lift p.closed hu
  exact ⟨y,fun h => hv (by rw [h,map_zero]),p.placed.weight p.closed hw⟩

variable [Algebra.FiniteType K B]

theorem chamber (red : G.Reductive) (redL : L.Reductive) :
    ∃ (J : L.Flag) (e : J.Data) (u : F.P →ₗ[ℤ] J.P),
      Placement d ι J.T u ∧ d.roots.image u = e.roots := by
  obtain ⟨η,hη⟩ := p.direction red
  have hm : T.Maximal := p.maximal red
  obtain ⟨P,N,hP,hN,hPN,hpos⟩ := inherited_chamber redL T hm (p.regular red hη)
  let D : L.Flag := ⟨r,T,hm,P,N,hP,hN,hPN⟩
  obtain ⟨b⟩ := D.data_exists redL
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hsub (x : D.P) (hx : x ∈ b.roots) : ∃ a ∈ d.roots, ρ a = x := by
    obtain ⟨hx',v,hv,hne,hw⟩ := (b.positive _).mp hx
    obtain ⟨a,ha,rfl⟩ := p.signed red hx' hne hw
    have hp := hpos _ hx' _ hv hne hw
    rw [hη] at hp
    exact ⟨a,rank.support.positive_iff.mpr ⟨ha,hp⟩,rfl⟩
  refine ⟨D,b,ρ,p,?_⟩
  ext x
  rw [Finset.mem_image]
  refine ⟨?_,hsub x⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨v,hv,hw⟩ := p.root red ha
  have hp := rank.support.positive _ ha
  have hx : ρ a ≠ 0 := by
    intro h
    rw [← hη,h,zero_pair] at hp
    exact lt_irrefl _ hp
  have h := (b.signed_roots redL _).mpr ⟨hx,v,hv,hw⟩
  rcases (b.mem_signedRoots _).mp h with h'|h'
  · exact h'
  obtain ⟨c,hc,he⟩ := hsub _ h'
  have hq := rank.support.positive _ hc
  rw [← hη,he,neg_pair,hη] at hq
  omega

end Placement
end
end PhaseTwo.ManuscriptLate.Classical
