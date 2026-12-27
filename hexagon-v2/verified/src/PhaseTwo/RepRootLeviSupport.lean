import PhaseTwo.RepRootMoves
import PhaseTwo.IntervalLift

/-!
# Support of the corrected block on the larger Levi
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h

local notation "Top" => secondRoot (αr)

local notation "Tₐ" => p.operatorAt g.root

variable (e : RootEnds g h)

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    (hs : Function.Surjective π)
    (hp : ∀ b, π b = 0 ↔ Lattice.pair b (d.coroot a) = 0)
local notation "Sₐ" => subtorus F.T hs
local notation "Jₐ" => Torus.central (subtorus F.T hs) ⊤

open _root_.PhaseTwo.Residual
variable {Q : AffineGroup K B} (P : LieProjection (subtorus F.T hs) Q)

local notation "Up" => g.up h
variable {l m : G.Point K}
open _root_.PhaseTwo.Interval
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r}
    (hτ : Function.Surjective τ) (ha : τ a = 0)
local notation "S₊" => subtorus F.T hτ
local notation "L₊" => transverse (subtorus F.T hτ)
local notation "V₊" => subgroupLie (transverse (subtorus F.T hτ))

include red in
theorem larger_weight (hb : τ b = 0) (hu : F.T.Weight b u) : u ∈ V₊ := by
  apply central_of_ad red
  intro t
  rw [subtorus_at,hu,character_pull,hb,character_zero,Units.val_one,one_smul]

include g h red ha

theorem larger_shift (hu : u ∈ V₊) : Sh u ∈ V₊ ∧ Up u ∈ V₊ := by
  obtain ⟨s,w,hw,hx⟩ := F.T.ad_expansion_subgroup (torus_subcentral F.T hτ) hu
  have hh (i) (hi : i ∈ s) : Sh (w i) ∈ V₊ ∧ Up (w i) ∈ V₊ := by
    obtain ⟨hv,hn,hm⟩ := hw i hi
    have hz := subcentral_weight F.T hτ hm hv hn
    constructor
    · apply larger_weight red hτ _ (g.landing_weight h hv)
      unfold landing
      split
      · rw [map_sub,hz,ha,sub_zero]
      exact hz
    by_cases hc : d.StringCenter a i
    · exact larger_weight red hτ (by rw [map_add,ha,hz,add_zero]) (g.up_weight h hc hv)
    rw [g.up_zero h hc hv]
    exact Submodule.zero_mem _
  rw [← hx,map_sum,map_sum]
  exact ⟨Submodule.sum_mem _ (fun i hi => (hh i hi).1),
    Submodule.sum_mem _ (fun i hi => (hh i hi).2)⟩

theorem larger_block (hl : SliceMoves g h hs l)
    (hu : u ∈ V₊) (hu' : u ∈ subgroupLie Jₐ) (hz : G.rsq u = 0)
    (y : rootVariable (αr)) (hy : y.val - localAd l u ∈ K ∙ Hₐ) (t : e.params) :
    localAd l⁻¹ (rootLift g h e (y,t)) ∈ V₊ := by
  let M := (V₊).comap (localAd l⁻¹)
  have h₀ (x : G.lie) (hx : x ∈ V₊) : localAd l x ∈ M := by
    rw [Submodule.mem_comap,← localAd_mul,inv_mul_cancel,localAd_one]
    exact hx
  have hf : Fₐ ∈ M := by
    rw [Submodule.mem_comap,hl.inv.lower]
    exact larger_weight red hτ (by rw [map_neg,ha,neg_zero]) (p.vectors_weight g.root)
  have he : Eₐ ∈ M := by
    rw [Submodule.mem_comap,hl.inv.upper]
    exact larger_weight red hτ ha (αr).plus.vector_weight
  have hH : Hₐ ∈ M := by
    rw [Submodule.mem_comap,hl.inv.coroot]
    exact larger_weight red hτ (map_zero _) (F.T.tangent_weight_zero (αr).coroot_mem)
  obtain ⟨h₁,h₂⟩ := larger_shift g h red hτ ha hu
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hy
  have hky : y.val = k • Hₐ + localAd l u := by rw [hk,sub_add_cancel]
  have hw : Sh y.val ∈ M := by
    rw [hky,map_add,map_smul,g.shifted_coroot h,hl.shift _ hu' hz]
    exact M.add_mem (M.smul_mem _ hH) (h₀ _ h₁)
  have hp : Up y.val ∈ M := by
    rw [hky,map_add,map_smul,g.up_zero h (fun hc => hc.ne rfl)
      (F.T.tangent_weight_zero (αr).coroot_mem),smul_zero,zero_add,hl.peak _ hu' hz]
    exact h₀ _ h₂
  have hu₁ (c : K) : lowBlock g h c y.val ∈ M := M.add_mem (M.smul_mem _ hf) hw
  have hu₂ (c : K) : Top (lowBlock g h c y.val) ∈ M := by
    rw [lowBlock,map_add,map_smul,secondRoot_F g,top_shift g h y.property.1]
    exact M.add_mem (M.smul_mem _ he) hp
  exact M.add_mem (M.smul_mem _ (hu₁ _)) (M.smul_mem _ (hu₂ _))


end PhaseTwo.Rep
