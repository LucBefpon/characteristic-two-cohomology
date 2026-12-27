import LeviCheck.PositionChamber
import LeviCheck.PositionGeneration

/-!
# A geometric Levi as a standard Levi for a suitable ambient flag

Start with the specified flag on the Levi. The closed immersion identifies
its torus with a maximal torus in the ambient group. Restricting characters
to the centralizing torus detects exactly the signed Levi roots. A regular
perturbation specifies a Borel in which the positive Levi roots are the
zero face of a nonnegative integral functional. Indecomposable roots of
that face are simple in the ambient system. The last step compares the
actual one-parameter groups for arbitrary choices of rank-one parameters.
-/

noncomputable section
namespace LeviCheck.Position

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AstraSprint.Levi

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}
  {FL : L.Flag} {FG : G.Flag} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] FG.P}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem tangent_weight_iff (hi : ι.ClosedImmersion) (hm : Matches ι e)
    (a : FL.P) (v : L.lie) :
    FL.T.Weight a v ↔ FG.T.Weight (e a) (ι.tangent v) := by
  constructor
  · intro hw u
    obtain ⟨t,rfl⟩ := Matches.onto e u
    rw [← hm,← Hom.adjoint_map,hw,map_smul,character_pull,LinearEquiv.coe_coe,
      e.symm_apply_apply]
  · intro hw t
    apply ι.inj_tangent hi
    have h := hw (pullPoints K e.symm.toLinearMap t)
    rw [← hm,← Hom.adjoint_map,character_pull,LinearEquiv.coe_coe,
      e.symm_apply_apply] at h
    rw [map_smul]
    exact h

omit [Algebra.FiniteType K B] in
private theorem tangent_image (redL : L.Reductive) (ι : L.Hom G) (v : L.lie) :
    ι.tangent v ∈ subgroupLie (ι.point (R := K)).range := by
  intro b hb
  have he : ι.pull b = 0 := L.separating_of_smooth redL.smooth fun g => by
    rw [← Hom.point_eval,hb _ ⟨g,rfl⟩,map_zero]
  rw [Hom.tangent_apply,he,map_zero]

omit [Algebra.FiniteType K B] in
private theorem central_torus_le (redL : L.Reductive) (hi : ι.ClosedImmersion)
    (hm : Matches ι e) {r : ℕ} (S : G.Torus r)
    (hS : (ι.point (R := K)).range = S.central ⊤) : S.τ.range ≤ FG.T.τ.range := by
  intro t ht
  have ht' : t ∈ (ι.point (R := K)).range := by
    rw [hS]
    exact S.le_central (H := ⊤) le_top ht
  obtain ⟨s,rfl⟩ := ht'
  have hs : s ∈ Subgroup.center (L.Point K) := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply hi.injective (S := K)
    rw [map_mul,map_mul]
    have hx : ι.point x ∈ S.central ⊤ := by rw [← hS]; exact ⟨x,rfl⟩
    exact (Subgroup.mem_centralizer_iff.mp (S.central_commutes _ hx) _ ht).symm
  obtain ⟨u,rfl⟩ := center_le_torus redL FL.T FL.maximal hs
  exact ⟨_,(hm u).symm⟩

omit [Algebra.FiniteType K A] in
private theorem tangent_zero_iff (redG : G.Reductive)
    {r : ℕ} (S : G.Torus r) (hS : (ι.point (R := K)).range = S.central ⊤)
    (f : FG.P →ₗ[ℤ] Lattice r) (hf : ∀ t, S.τ t = FG.T.τ (pullPoints K f t))
    {a : FG.P} {v : G.lie} (hv : v ≠ 0) (hw : FG.T.Weight a v) :
    v ∈ subgroupLie (ι.point (R := K)).range ↔ f a = 0 := by
  have hclosed : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
    fun _ h => (h (Subgroup.mem_top _)).elim
  rw [hS,S.central_lie hclosed (redG.connected K) le_top]
  constructor
  · rintro ⟨_,h⟩
    by_contra hn
    obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
    have ht' := h t
    rw [hf,hw,character_pull] at ht'
    exact ht (Units.ext (smul_left_injective K hv ht'))
  · intro he
    refine ⟨?_,fun t => ?_⟩
    · intro b hb
      have hz : b = 0 := G.separating_of_smooth redG.smooth fun g => by
        rw [hb g (Subgroup.mem_top _),map_zero]
      rw [hz,map_zero]
    · rw [hf,hw,character_pull,he]

/-- A cocharacter of the common torus whose vanishing set on the signed
ambient roots is exactly the system of signed Levi roots. -/
theorem central_line (redL : L.Reductive) (redG : G.Reductive)
    (hι : IsLevi ι) (hm : Matches ι e) (dL : FL.Data) (dG : FG.Data) :
    ∃ y : FG.Y, ∀ a : FL.P, a ∈ dL.signedRoots ↔
      e a ∈ dG.signedRoots ∧ Lattice.pair (e a) y = 0 := by
  obtain ⟨r,S,hS⟩ := hι.2
  obtain ⟨f,hf,_⟩ := FG.T.laurent_map S.τ S.regular (central_torus_le redL hι.1 hm S hS)
  let D := (dG.signedRoots.image f).erase 0
  obtain ⟨w,hw⟩ := Lattice.avoid D (fun _ h => (Finset.mem_erase.mp h).1)
  refine ⟨dualMap f w,fun a => ?_⟩
  rw [dual_pair]
  constructor
  · intro ha
    obtain ⟨ha0,v,hv,hvwt⟩ := (dL.signed_roots redL _).mp ha
    have hne : ι.tangent v ≠ 0 := fun he => hv (ι.inj_tangent hι.1 (he.trans (map_zero _).symm))
    have ht := (tangent_weight_iff hι.1 hm a v).mp hvwt
    have hz := (tangent_zero_iff redG S hS f hf hne ht).mp (tangent_image redL ι v)
    refine ⟨(dG.signed_roots redG _).mpr ⟨(map_ne_zero_iff e e.injective).mpr ha0,
      ι.tangent v,hne,ht⟩,?_⟩
    rw [hz,zero_pair]
  · rintro ⟨ha,hz⟩
    have hf0 : f (e a) = 0 := by
      by_contra hn
      exact hw _ (Finset.mem_erase.mpr ⟨hn,Finset.mem_image_of_mem f ha⟩) hz
    obtain ⟨ha0,v,hv,ht⟩ := (dG.signed_roots redG _).mp ha
    obtain ⟨x,rfl⟩ := tangent_lift hι.1 ((tangent_zero_iff redG S hS f hf hv ht).mpr hf0)
    exact (dL.signed_roots redL _).mpr ⟨(map_ne_zero_iff e e.injective).mp ha0,x,
      fun he => hv (by rw [he,map_zero]),(tangent_weight_iff hι.1 hm a x).mpr ht⟩

/-- The positive Levi roots are a zero face of the ambient positive system.
The first flag is the supplied flag on the Levi. -/
theorem position_by_line (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) {FL : L.Flag} (dL : FL.Data) :
    ∃ (FG : G.Flag) (dG : FG.Data) (e : FL.P ≃ₗ[ℤ] FG.P) (y : FG.Y),
      Matches ι e ∧ (∀ a, a ∈ dL.roots ↔
        e a ∈ dG.roots ∧ Lattice.pair (e a) y = 0) ∧
      ∀ b ∈ dG.roots, 0 ≤ Lattice.pair b y := by
  obtain ⟨F,e,he⟩ := common_torus redL redG ι hι FL
  obtain ⟨d⟩ := F.data_exists redG
  obtain ⟨y,hy⟩ := central_line redL redG hι he dL d
  let w := dualMap e.symm.toLinearMap dL.twiceRho
  have hw (a : FL.P) : Lattice.pair (e a) w = dL.height a := by
    rw [show w = _ from rfl,dual_pair,LinearEquiv.coe_coe,e.symm_apply_apply]
    rfl
  obtain ⟨C,hC⟩ := ordered_chamber redG d y w
  obtain ⟨d'⟩ := C.flag.data_exists redG
  have hs := (dL.index_geometry redL).1
  refine ⟨C.flag,d',e,y,he,fun a => ?_,fun b hb => ?_⟩
  · constructor
    · intro ha
      obtain ⟨hsg,hz⟩ := (hy a).mp (positive_signed ha)
      exact ⟨(hC d' _ hsg).1 (.inr ⟨hz,(hw a).symm ▸ hs.positive a ha⟩),hz⟩
    · rintro ⟨ha,hz⟩
      have hsg := ((C.roots redG d d' (e a)).mp ha).1
      have hsgL := (hy a).mpr ⟨hsg,hz⟩
      have hp := ((hC d' _ hsg).2 ha).2 hz
      rw [hw] at hp
      refine ((dL.mem_signedRoots _).mp hsgL).resolve_right fun hn => ?_
      have hneg := hs.positive _ hn
      rw [height,neg_pair] at hneg
      rw [height] at hp
      omega
  · exact ((hC d' _ ((C.roots redG d d' b).mp hb).1).2 hb).1

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
/-- Indecomposability on the zero face implies indecomposability in the
ambient positive system. -/
theorem simple_of_face {dL : FL.Data} {dG : FG.Data} {y : FG.Y}
    (hface : ∀ a, a ∈ dL.roots ↔ e a ∈ dG.roots ∧ Lattice.pair (e a) y = 0)
    (hpos : ∀ b ∈ dG.roots, 0 ≤ Lattice.pair b y) {a : FL.P}
    (ha : a ∈ simpleRoots dL.roots) : e a ∈ simpleRoots dG.roots := by
  obtain ⟨hr,hns⟩ := mem_simpleRoots.mp ha
  obtain ⟨he,hz⟩ := (hface a).mp hr
  refine mem_simpleRoots.mpr ⟨he,fun b hb c hc hbc => ?_⟩
  have hs : Lattice.pair b y + Lattice.pair c y = 0 := by rw [← add_pair,hbc,hz]
  have hb' := hpos _ hb
  have hc' := hpos _ hc
  have hroot (x : FG.P) (hx : x ∈ dG.roots) (hx' : Lattice.pair x y = 0) :
      e.symm x ∈ dL.roots := by
    rw [hface,e.apply_symm_apply]
    exact ⟨hx,hx'⟩
  exact hns _ (hroot b hb (by omega)) _ (hroot c hc (by omega))
    (by rw [← map_add,hbc,e.symm_apply_apply])

/-- Transfer a scaled one-parameter group along the inclusion. -/
def push_parameter (h : Matches ι e) {a : FL.P} {b : FG.P}
    (p : FL.Parameter a) (he : e a = b) : FG.Parameter b where
  u x := ι.point (p.u x)
  zero := by rw [p.zero,map_one]
  add x y := by rw [p.add,map_mul]
  regular z := p.regular (ι.pull z)
  scales t x := by
    obtain ⟨s,rfl⟩ := Matches.onto e t
    rw [← h,← map_inv,← map_mul,← map_mul,p.scales,← he,character_pull,
      LinearEquiv.coe_coe,e.symm_apply_apply]

omit [Algebra.FiniteType K A] in
/-- For any common torus chart, a positive root mapping to a positive
root carries both parameter groups to their counterparts by dilation. -/
theorem parameter_pair (redG : G.Reductive) (h : Matches ι e)
    {dL : FL.Data} {dG : FG.Data} (pL : dL.RootGroups) (pG : dG.RootGroups)
    (a : FL.P) (ha : a ∈ dL.roots) (hb : e a ∈ dG.roots) :
    ∃ c c' : K, ∀ t : K,
      ι.point ((pL.root a ha).plus.u t) = (pG.root (e a) hb).plus.u (c*t) ∧
      ι.point ((pL.root a ha).minus.u t) = (pG.root (e a) hb).minus.u (c'*t) := by
  obtain ⟨rank,hd⟩ := root_structure K G redG FG dG
  let r := pL.root a ha
  let s := pG.root (e a) hb
  obtain ⟨c,hc⟩ := Parameter.unique_up_to_scale rank.support hd rank (positive_signed hb)
    (push_parameter h r.plus rfl) s.plus (s.plus_vector rank.support hd hb)
  obtain ⟨c',hc'⟩ := Parameter.unique_up_to_scale rank.support hd rank (negative_signed hb)
    (push_parameter h r.minus (map_neg _ _)) s.minus (s.minus_vector rank.support hd hb)
  exact ⟨c,c',fun t => ⟨hc t,hc' t⟩⟩

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
/-- For a closed immersion the two dilations are invertible. -/
theorem scale_nonzero (hi : ι.ClosedImmersion)
    {dL : FL.Data} {dG : FG.Data} {a : FL.P} {b : FG.P}
    (ha : a ∈ dL.roots) (r : dL.Root a) (s : dG.Root b) (c c' : K)
    (h : ∀ t : K, ι.point (r.plus.u t) = s.plus.u (c*t) ∧
      ι.point (r.minus.u t) = s.minus.u (c'*t)) : c ≠ 0 ∧ c' ≠ 0 := by
  constructor
  · intro hc
    apply r.plus_nontrivial ha
    intro t
    apply hi.injective (S := K)
    rw [(h t).1,hc,zero_mul,s.plus.zero,map_one]
  · intro hc
    apply r.minus_nontrivial ha
    apply hi.injective (S := K)
    rw [(h 1).2,hc,zero_mul,s.minus.zero,map_one]

/-- Standard position of any geometric Levi with the specified Levi flag.
The coefficients work for all parameters of either sign simultaneously. -/
theorem exists_standard (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) {FL : L.Flag} (dL : FL.Data) :
    ∃ (FG : G.Flag) (dG : FG.Data) (e : FL.P ≃ₗ[ℤ] FG.P), Matches ι e ∧
      ∀ (pL : dL.RootGroups) (pG : dG.RootGroups) (a : FL.P) (ha : a ∈ dL.roots),
        a ∈ simpleRoots dL.roots →
        ∃ (b : FG.P) (hb : b ∈ dG.roots), b ∈ simpleRoots dG.roots ∧
          ∃ c c' : K, ∀ t : K,
            ι.point ((pL.root a ha).plus.u t) = (pG.root b hb).plus.u (c*t) ∧
            ι.point ((pL.root a ha).minus.u t) = (pG.root b hb).minus.u (c'*t) := by
  obtain ⟨FG,dG,e,_,he,hface,hpos⟩ := position_by_line redL redG ι hι dL
  refine ⟨FG,dG,e,he,fun pL pG a ha hs => ⟨e a,((hface a).mp ha).1,
    simple_of_face hface hpos hs,?_⟩⟩
  exact parameter_pair redG he pL pG a ha ((hface a).mp ha).1

-- Private declarations are audited here while in scope.
#check @tangent_image
#print axioms tangent_image
#check @central_torus_le
#print axioms central_torus_le
#check @tangent_zero_iff
#print axioms tangent_zero_iff

end LeviCheck.Position
end
