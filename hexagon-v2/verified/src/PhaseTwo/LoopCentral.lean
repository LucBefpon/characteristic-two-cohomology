import PhaseTwo.LoopSaturated

/-!
# Characterizing the roots of an arbitrary Levi by one cocharacter

After matching maximal torus charts, the torus defining the centralizer
lies inside the ambient maximal torus. Its character restriction cuts
out the signed roots of the Levi. A single integral cocharacter detects
these same zeros on the finite set of ambient roots.
-/
namespace PhaseTwo.Loop
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Splitting CharTwo.PhaseTwo.AC
open CharTwo.AstraSprint.Levi CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B}
    {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P} {μ : F.Y}

open PhaseTwo.Rep

omit [IsAlgClosed K] in
theorem tangent_weight (hc : ι.ClosedImmersion) (h : Matches ι e) (a : FL.P) (v : L.lie) :
    FL.T.Weight a v ↔ F.T.Weight (e a) (ι.tangent v) := by
  constructor
  · intro hv u
    obtain ⟨t,rfl⟩ := Matches.onto e u
    rw [← h,← Hom.adjoint_map,hv,map_smul,character_pull,
      LinearEquiv.coe_coe,e.symm_apply_apply]
  intro hv t
  apply ι.inj_tangent hc
  have he := hv (pullPoints K e.symm.toLinearMap t)
  rw [← h,← Hom.adjoint_map,character_pull,LinearEquiv.coe_coe,e.symm_apply_apply] at he
  rw [map_smul]
  exact he

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

omit [Algebra.FiniteType K B] in
theorem defining_subtorus (red : G.Reductive) (d : F.Data) (h : Matches ι e)
    {s : ℕ} (T : G.Torus s) (hT : (ι.point (R := K)).range = T.central ⊤) :
    ∃ π : F.P →ₗ[ℤ] CharTwo.Lattice s, ∀ t, T.τ t = F.T.τ (pullPoints K π t) := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have ht : T.τ.range ≤ F.T.τ.range := by
    intro x hx
    apply fixed_regular red F.T rank.central (regular_line rank.support)
    intro u
    obtain ⟨t,rfl⟩ := Matches.onto e u
    rw [← h]
    have hm : ι.point (FL.T.τ t) ∈ T.central ⊤ := by
      rw [← hT]
      exact ⟨_,rfl⟩
    exact Subgroup.mem_centralizer_iff.mp (T.central_commutes _ hm) _ hx
  exact (F.T.laurent_map T.τ T.regular ht).exists

omit [Algebra.FiniteType K A] in
theorem tangent_image (redL : L.Reductive) (ι : L.Hom G) (v : L.lie) :
    ι.tangent v ∈ subgroupLie (ι.point (R := K)).range := by
  intro a ha
  have he : ι.pull a = 0 := L.separating_of_smooth redL.smooth fun g => by
    rw [← Hom.point_eval,ha _ ⟨g,rfl⟩,map_zero]
  rw [Hom.tangent_apply,he,map_zero]

theorem signed_face (red : G.Reductive) (redL : L.Reductive)
    (d : F.Data) (dL : FL.Data) (h : Matches ι e) (hι : IsLevi ι) :
    ∃ μ : F.Y, ∀ a, a ∈ dL.signedRoots ↔
      e a ∈ d.signedRoots ∧ Lattice.pair (e a) μ = 0 := by
  obtain ⟨hc,s,T,hT⟩ := hι
  obtain ⟨π,hπ⟩ := defining_subtorus red d h T hT
  obtain ⟨y,hy⟩ := Lattice.separates (insert 0 (d.signedRoots.image π))
  let μ := dualMap π y
  have hμ (a) (ha : a ∈ d.signedRoots) : Lattice.pair a μ = 0 ↔ π a = 0 := by
    rw [show μ = dualMap π y from rfl,dual_pair]
    refine ⟨fun he => hy (Finset.mem_insert_of_mem (Finset.mem_image_of_mem π ha))
      (Finset.mem_insert_self _ _) (he.trans (zero_pair _).symm),?_⟩
    intro he
    rw [he,zero_pair]
  refine ⟨μ,fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨hn,v,hv,hw⟩ := (dL.signed_roots redL a).mp ha
    have hw' := (tangent_weight hc h _ _).mp hw
    have hv' : ι.tangent v ≠ 0 := fun hz => hv (ι.inj_tangent hc (hz.trans (map_zero _).symm))
    have hs : e a ∈ d.signedRoots := (d.signed_roots red _).mpr
      ⟨fun hz => hn (e.injective (hz.trans (map_zero e).symm)),_,hv',hw'⟩
    refine ⟨hs,(hμ _ hs).mpr ?_⟩
    by_contra hn'
    obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn'
    have him := tangent_image redL ι v
    rw [hT] at him
    have he := central_ad T him t
    rw [hπ,hw',character_pull] at he
    apply ht
    rw [character_zero]
    exact Units.ext (smul_left_injective K hv' (he.trans (one_smul K _).symm))
  rintro ⟨ha,he⟩
  have hzero := (hμ _ ha).mp he
  obtain ⟨hn,v,hv,hw⟩ := (d.signed_roots red _).mp ha
  have hmem : v ∈ subgroupLie (ι.point (R := K)).range := by
    rw [hT]
    have hcl : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
      fun _ h => (h (Subgroup.mem_top _)).elim
    apply (T.central_lie hcl (red.connected K) le_top).mpr
    constructor
    · intro b hb
      have he' : b = 0 := G.separating_of_smooth red.smooth fun g => by
        rw [hb g (Subgroup.mem_top _),map_zero]
      rw [he',map_zero]
    intro t
    rw [hπ,hw,character_pull,hzero]
  obtain ⟨w,rfl⟩ := tangent_lift hc hmem
  exact (dL.signed_roots redL _).mpr ⟨fun hz => hn (by rw [hz,map_zero]),w,
    fun hz => hv (by rw [hz,map_zero]),(tangent_weight hc h _ _).mpr hw⟩

end
end PhaseTwo.Loop
