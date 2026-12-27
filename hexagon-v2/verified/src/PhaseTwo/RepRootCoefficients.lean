import PhaseTwo.RepRootProjection

/-!
# The two polynomial correction coefficients

The formulas are uniform whether or not the coroot tangent is zero.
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


def rootError (x : G.lie) :=
  G.rsq (Sh x) - Sh (omitCoroot (αr) (G.rsq x))

def rootCoeff (b : K) (x : G.lie) :=
  b + readCoroot (αr) (rootError g h x)

def rootDenom (c : K) (x : G.lie) :=
  1 + readCoroot (αr) (G.rsq (G.model.ad Eₐ (lowBlock g h c x)) - Hₐ)

theorem rootCoeff_zero : rootCoeff g h 0 0 = 0 := by
  rw [rootCoeff,rootError,map_zero,G.local_rsq_zero,map_zero,map_zero,sub_self,map_zero,add_zero]

theorem rootDenom_zero : rootDenom g h 1 0 = 1 := by
  rw [rootDenom,low_middle,one_smul,map_zero,map_zero,add_zero,
    Root.coroot_square,sub_self,map_zero,add_zero]

theorem rootTop_omit (x : G.lie) :
    Top (Sh (omitCoroot (αr) x)) = Top (Sh x) := by
  rw [omitCoroot_apply,map_sub,map_smul,g.shifted_coroot h,map_sub,map_smul,
    secondRoot_H g,smul_zero,sub_zero]

include ht red

theorem rootError_mem (hu : u ∈ d.flatSpace a) :
    rootError g h u ∈ K ∙ Hₐ := by
  rw [rootError,omitCoroot_apply,map_sub,map_smul,g.shifted_coroot h,sub_sub_eq_add_sub,
    add_sub_right_comm]
  exact Submodule.add_mem _ (shift_sq_error g h ht red hu)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem rootCoeff_eq (b c : K) (hu : u ∈ d.flatSpace a) (hb : b • Hₐ = 0) :
    G.rsq (lowBlock g h c u) = Sh (omitCoroot (αr) (G.rsq u)) + rootCoeff g h b u • Hₐ := by
  rw [low_square g h c hu,rootCoeff,add_smul,hb,zero_add,
    readCoroot_span (αr) (rootError_mem g h ht red hu),rootError,add_sub_cancel]

theorem rootDenom_eq (c : K) (hu : u ∈ d.flatSpace a) :
    rootDenom g h c u • Hₐ = G.rsq (G.model.ad Eₐ (lowBlock g h c u)) := by
  have hm := (K ∙ Hₐ).sub_mem (low_middle_square g h ht red c hu)
    (Submodule.mem_span_singleton_self _)
  rw [rootDenom,add_smul,one_smul,readCoroot_span (αr) hm,add_sub_cancel]

theorem rootBracket_eq (c : K) (hu : u ∈ d.flatSpace a) :
    let A := lowBlock g h c u
    G.model.ad A (Top A) =
      Top (Sh (omitCoroot (αr) (G.rsq u))) + rootDenom g h c u • Hₐ := by
  obtain ⟨he,_⟩ := low_compare g h ht red c hu
  rw [rootTop_omit,rootDenom_eq g h ht red c hu,← he,
    add_comm (G.rsq _),add_assoc,twice K,add_zero]


end PhaseTwo.Rep
