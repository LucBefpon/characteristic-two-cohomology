import PhaseTwo.RepRootPath
import PhaseTwo.RepRootCompare

/-!
# Exact block identities at a root vector

The quadratic path of the positive root on the bottom term determines
the top term. Comparing squares along this path produces the correction
bracket, including all contributions of the string centers.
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


def lowBlock (c : K) (x : G.lie) := c • Fₐ + Sh x

theorem low_origin : lowBlock g h 1 0 = Fₐ := by
  rw [lowBlock,one_smul,map_zero,add_zero]

theorem low_square (c : K) (hu : u ∈ d.flatSpace a) :
    G.rsq (lowBlock g h c u) = G.rsq (Sh u) := by
  have hk : G.model.ad Fₐ (Sh u) = 0 := g.shifted_flat h hu
  rw [lowBlock,lie_square_sum,lie_square_smul,p.vectors_square g.root,smul_zero,zero_add,
    G.model.ad_symm,map_smul,G.model.ad_symm (Sh u),hk,smul_zero,add_zero]

theorem low_middle (c : K) (u : G.lie) :
    G.model.ad Eₐ (lowBlock g h c u) = c • Hₐ + G.model.ad Eₐ (Sh u) := by
  rw [lowBlock,map_add,map_smul,G.model.ad_symm Eₐ Fₐ,p.vectors_eq g.root,
    Root.coroot_bracket _ g.root]

theorem low_path (c : K) (hu : u ∈ d.flatSpace a) (z : K) :
    localAd ((αr).plus.u z) (lowBlock g h c u) =
      lowBlock g h c u + z • G.model.ad Eₐ (lowBlock g h c u) +
        z^2 • Top (lowBlock g h c u) := by
  have hf := (root_path_weight g (αr) (p.vectors_weight g.root)
    (by rw [neg_pair,g.two]) z).1
  rw [lowBlock,map_add,map_smul,hf,root_path_shift g h hu,map_add,map_add,
    map_smul,map_smul,smul_add,smul_add,smul_add,smul_add,smul_comm z c,smul_comm (z^2) c]
  abel

include ht red

theorem low_middle_square (c : K) (hu : u ∈ d.flatSpace a) :
    G.rsq (G.model.ad Eₐ (lowBlock g h c u)) ∈ K ∙ Hₐ := by
  have hm := middle_of_shift g h hu
  have hc : G.model.ad Hₐ (G.model.ad Eₐ (Sh u)) = 0 :=
    g.coroot_central p (middle_flat g hm)
  rw [low_middle,lie_square_sum,lie_square_smul,Root.coroot_square,
    G.model.ad_symm (c • Hₐ),map_smul,G.model.ad_symm _ Hₐ,hc,smul_zero,add_zero]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (middle_square g h ht red hm)

theorem low_square_path (c : K) (hu : u ∈ d.flatSpace a) (z : K) :
    localAd ((αr).plus.u z) (G.rsq (lowBlock g h c u)) =
      G.rsq (lowBlock g h c u) + z • G.model.ad Eₐ (G.rsq (lowBlock g h c u)) +
        z^2 • Top (Sh (G.rsq u)) := by
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (shift_sq_error g h ht red hu)
  have he : G.rsq (lowBlock g h c u) = k • Hₐ + Sh (G.rsq u) :=
    (low_square g h c hu).trans (sub_eq_iff_eq_add.mp hk.symm)
  have hw := F.T.tangent_weight_zero (Root.coroot_mem (αr))
  have hp := (root_path_weight g (αr) hw (by rw [zero_pair];decide) z).1
  rw [secondRoot_H g,smul_zero,add_zero] at hp
  rw [he,map_add,map_smul,hp,root_path_shift g h (flat_square_closed g h ht red hu),
    map_add,map_smul,smul_add,smul_add,smul_comm z k]
  abel

theorem low_compare (c : K) (hu : u ∈ d.flatSpace a) :
    let A := lowBlock g h c u
    G.rsq (G.model.ad Eₐ A) + G.model.ad A (Top A) = Top (Sh (G.rsq u)) ∧
      G.rsq (Top A) = 0 := by
  apply quadratic_compare _ _ _ (G.model.ad Eₐ (G.rsq (lowBlock g h c u)))
  intro z
  rw [← low_path g h c hu,localAd_sq,low_square_path g h ht red c hu]

theorem low_correction (c k : K) (hu : u ∈ d.flatSpace a) :
    let A := lowBlock g h c u
    G.rsq (A + k • Top A) =
      G.rsq (Sh u) + k • (Top (Sh (G.rsq u)) + G.rsq (G.model.ad Eₐ A)) := by
  let A := lowBlock g h c u
  obtain ⟨he,hz⟩ := low_compare g h ht red c hu
  have hh : G.model.ad A (Top A) = Top (Sh (G.rsq u)) + G.rsq (G.model.ad Eₐ A) := by
    rw [← he,add_comm (G.rsq _),add_assoc,twice K,add_zero]
  change G.rsq (A + k • Top A) = _
  rw [lie_square_sum,lie_square_smul,hz,smul_zero,add_zero,map_smul,hh]
  rw [low_square g h c hu]


end PhaseTwo.Rep
