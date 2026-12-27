import PhaseTwo.RepCascadeImage
import PhaseTwo.RepMovingPoint
import PhaseTwo.RepMatch
import PhaseTwo.RepGroup
import PhaseTwo.ChartFixed

/-!
# The matching formula in the ambient Borel

The positive system on the moving Levi is inherited from the given
ambient flag. Pushing each positive root parameter through the common
torus proves the Borel inclusion. A toral adjustment then deals with
arbitrary involutive lifts and arbitrary choices of the root parameters.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open PhaseTwo.Rep PhaseTwo.Chart

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}

private def push_parameter (h : Matches ι e) {a : FL.P} (p : FL.Parameter a) :
    F.Parameter (e a) where
  u x := ι.point (p.u x)
  zero := by rw [p.zero,map_one]
  add x y := by rw [p.add,map_mul]
  regular b := p.regular (ι.pull b)
  scales t x := by
    obtain ⟨s,rfl⟩ := Matches.onto e t
    rw [← h,← map_inv,← map_mul,← map_mul,p.scales,character_pull,
      LinearEquiv.coe_coe,e.symm_apply_apply]

theorem positive_map (red : G.Reductive) (redL : L.Reductive)
    (h : RootPosition d ι dL e w) {x : L.Point K} (hx : x ∈ FL.plus) :
    ι.point x ∈ F.plus := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  rw [(dL.halves redL).1] at hx
  obtain ⟨_,⟨t,rfl⟩,y,hy,rfl⟩ := FL.T.half_mem.mp hx
  have hy' : y ∈ FL.U := by rw [(dL.radicals redL).1]; exact hy
  rw [map_mul,h.matches t]
  apply F.plus.mul_mem (F.torus_plus ⟨_,rfl⟩)
  suffices ι.point y ∈ F.U from this.1
  rw [(d.radicals red).1]
  let H := (F.T.rising d.twiceRho).toSubmonoid.comap (ι.point (R := K))
  let p := (dL.orderSectionData redL).parameters
  change y ∈ H
  refine (Submonoid.closure_le.mpr ?_ : _ ≤ H) (p.upper hy')
  rintro _ ⟨a,ha,s,rfl⟩
  exact ((push_parameter h.matches (p.root a ha).plus).contracted _
    (rank.support.positive _ ((h.positive a).mp ha).1) s).rising

theorem match_levi (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dL e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (r : dL.CascadeParameters) :
    ∃ b ∈ F.plus ⊓ (ι.point (R := K)).range,
      localAd b (ι.tangent r.X) = (psiPoint red ⟨n,hi⟩).val := by
  have hr := (r.manuscript redL).1
  have hm : (ι.point r.n : G.Point K)^2 = 1 := by rw [← map_pow,hr,map_one]
  obtain ⟨t,ht,he⟩ := conjugate_lifts_by_torus red d hn (h.implements redL r)
    ((invol_iff _).mp hi) ((invol_iff _).mp hm)
  have ht' : t ∈ (ι.point (R := K)).range := by
    obtain ⟨s,rfl⟩ := ht
    obtain ⟨q,rfl⟩ := Matches.onto e s
    exact ⟨_,h.matches q⟩
  let z := psiPoint redL ⟨r.n,hr⟩
  have hz : (expPoint redL z).val = r.n := congrArg Subtype.val (expPoint_psiPoint redL ⟨r.n,hr⟩)
  have hz' : FL.Implements (expPoint redL z).val dL.w₀.toLinearMap := by
    rw [hz]
    exact cascade_implements redL r
  obtain ⟨b,hb,hb'⟩ := match_cascade redL r z hz'
  have hu : tr (lieImage ι z) t = psiPoint red ⟨n,hi⟩ := by
    apply (expEquiv red).injective
    change expPoint red _ = expPoint red _
    rw [expPoint_psiPoint]
    apply Subtype.ext
    change (expPoint red (tr (lieImage ι z) t)).val = n
    refine (expPoint_equivariant red t (lieImage ι z)).trans ?_
    rw [show (expPoint red (lieImage ι z)).val =
      ι.point (expPoint redL z).val from expPoint_levi redL red ι hι z,hz,he]
  refine ⟨t * ι.point b,⟨F.plus.mul_mem (F.torus_plus ht) (positive_map red redL h hb),
    (ι.point (R := K)).range.mul_mem ht' ⟨_,rfl⟩⟩,?_⟩
  rw [localAd_mul,← Hom.adjoint_map,hb']
  exact congrArg Subtype.val hu

omit [Algebra.FiniteType K A] in
theorem norm_points (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    Set.range (fun t => F.T.τ t * (n⁻¹ * F.T.τ t * n)) =
      (fixed_torus F n : Set (G.Point K)) := by
  ext g
  constructor
  · rintro ⟨t,rfl⟩
    have ht : F.T.τ t ∈ F.T.τ.range := ⟨t,rfl⟩
    have hu := conjugated_torus hn ht
    refine ⟨F.T.τ.range.mul_mem ht hu,fixed_iff.mpr ?_⟩
    have hcomm : n⁻¹ * F.T.τ t * n * F.T.τ t = F.T.τ t * (n⁻¹ * F.T.τ t * n) := by
      obtain ⟨u,he⟩ := hu
      rw [← he,← map_mul,← map_mul,mul_comm]
    have hi' : n⁻¹ * (n⁻¹ * F.T.τ t * n) * n = F.T.τ t := by
      rw [(invol_iff _).mp hi,← mul_assoc,← mul_assoc,← sq,hi,one_mul,mul_assoc,← sq,hi,mul_one]
    rw [← conjugate_at,map_mul,conjugate_at,conjugate_at,hi',hcomm]
  rintro ⟨hg,hc⟩
  obtain ⟨u,hu,hu'⟩ := F.T.pow_surjective (M := 2) (by decide) hg
  have he : n⁻¹ * u * n = u := by
    apply torus_square_injective F.T (conjugated_torus hn hu) hu
    rw [← conjugate_at,← map_pow,hu',conjugate_at,fixed_iff.mp hc]
  obtain ⟨v,rfl⟩ := hu
  refine ⟨v,?_⟩
  change F.T.τ v * (n⁻¹ * F.T.τ v * n) = g
  rw [he,← sq,hu']

/-- Use the given involutive normalizer. The centralizer in the
conclusion is taken in the ambient group on all geometric points. -/
theorem match_moving (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    let H := moving_group F n
    let Tplus := Set.range (fun t => F.T.τ t * (n⁻¹ * F.T.τ t * n))
    ∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
      RootPosition d (Hull.incl H) dL e w ∧
      ∀ r : dL.CascadeParameters, ∃ b ∈ F.plus ⊓ Subgroup.centralizer Tplus,
        localAd b ((Hull.incl H).tangent r.X) = (psiPoint red ⟨n,hi⟩).val := by
  intro H Tplus
  obtain ⟨redL,hι,_,_,FL,dL,e,h,_⟩ := moving_data red d hn ((invol_iff _).mp hi)
  refine ⟨FL,dL,e,h,fun r => ?_⟩
  obtain ⟨b,⟨hb,hb'⟩,he⟩ := match_levi red redL hι h hn hi r
  have hc : G.Closed (H : Set (G.Point K)) := neutral_closed (Hull.centralizer_closed _)
  have hmem : b ∈ H := (Hull.rational H hc).le hb'
  refine ⟨b,⟨hb,?_⟩,he⟩
  change b ∈ Subgroup.centralizer (Set.range (fun t => F.T.τ t * (n⁻¹ * F.T.τ t * n)))
  rw [norm_points hn hi]
  exact neutral_le _ hmem

end PhaseTwo.ManuscriptOrbit
