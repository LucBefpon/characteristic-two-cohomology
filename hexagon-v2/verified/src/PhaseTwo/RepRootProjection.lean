import PhaseTwo.RepRootBlock

/-!
# A linear slice for the central coroot direction

The choice is made on weight zero, so the projection fixes every root line.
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

open scoped Classical

def readCoroot (r : d.Root a) : G.lie →ₗ[K] K :=
  if hr : r.corootTangent = 0 then 0 else
    (Module.Projective.exists_dual_eq_one K hr).choose.comp (d.weightProj 0)

def omitCoroot (r : d.Root a) : G.lie →ₗ[K] G.lie :=
  LinearMap.id - (LinearMap.toSpanSingleton K G.lie r.corootTangent).comp (readCoroot r)

def rootVariable (r : d.Root a) := d.flatSpace a ⊓ (readCoroot r).ker

theorem omitCoroot_apply (r : d.Root a) (x : G.lie) :
    omitCoroot r x = x - readCoroot r x • r.corootTangent := rfl

theorem readCoroot_one (r : d.Root a) (hr : r.corootTangent ≠ 0) :
    readCoroot r r.corootTangent = 1 := by
  rw [readCoroot,dite_eq_right hr,LinearMap.comp_apply,
    d.weightProj_same (F.T.tangent_weight_zero r.coroot_mem)]
  exact (Module.Projective.exists_dual_eq_one K hr).choose_spec

theorem readCoroot_span (r : d.Root a) (hu : u ∈ K ∙ r.corootTangent) :
    readCoroot r u • r.corootTangent = u := by
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hu
  by_cases hz : r.corootTangent = 0
  · rw [hz,smul_zero,smul_zero]
  rw [map_smul,readCoroot_one r hz,smul_eq_mul,mul_one]

theorem readCoroot_nonzero (r : d.Root a) (hb : b ≠ 0) (hu : F.T.Weight b u) :
    readCoroot r u = 0 := by
  unfold readCoroot
  split
  · rfl
  rw [LinearMap.comp_apply,d.weightProj_other hb.symm hu,map_zero]

theorem readCoroot_omit (r : d.Root a) (x : G.lie) :
    readCoroot r (omitCoroot r x) = 0 := by
  by_cases hr : r.corootTangent = 0
  · rw [readCoroot,dite_eq_left hr,LinearMap.zero_apply]
  rw [omitCoroot_apply,map_sub,map_smul,readCoroot_one r hr,smul_eq_mul,mul_one,sub_self]

theorem omitCoroot_zero (r : d.Root a) (x : G.lie) :
    omitCoroot r x = 0 ↔ x ∈ K ∙ r.corootTangent := by
  rw [omitCoroot_apply,sub_eq_zero]
  exact ⟨fun he => Submodule.mem_span_singleton.mpr ⟨_,he.symm⟩,
    fun hx => (readCoroot_span r hx).symm⟩

theorem omitCoroot_mem (r : d.Root a) (hu : u ∈ d.flatSpace a) (g : d.DominantRoot a) :
    omitCoroot r u ∈ rootVariable r := by
  refine ⟨?_,LinearMap.mem_ker.mpr (readCoroot_omit _ _)⟩
  rw [omitCoroot_apply]
  exact Submodule.sub_mem _ hu (Submodule.smul_mem _ _ (g.coroot_flat r))

theorem rootVariable_disjoint (r : d.Root a) (hu : u ∈ rootVariable r)
    (he : u ∈ K ∙ r.corootTangent) : u = 0 := by
  rw [← readCoroot_span r he,LinearMap.mem_ker.mp hu.2,zero_smul]

include h ht red in
def rootResidualSq (x : rootVariable (αr)) : rootVariable (αr) :=
  ⟨omitCoroot (αr) (G.rsq x.val),omitCoroot_mem _ (flat_square_closed g h ht red x.property.1) g⟩


end PhaseTwo.Rep
