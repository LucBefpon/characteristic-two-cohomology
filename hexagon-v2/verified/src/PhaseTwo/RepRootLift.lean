import PhaseTwo.RepRootCoefficients

/-!
# Clearing the denominator and the exact square equation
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


def correctedRoot (c b : K) (x : G.lie) :=
  let d := rootDenom g h c x
  let k := rootCoeff g h b x
  let A := lowBlock g h c x
  d^2 • A + (d*k) • Top A

def correctedEq (c b : K) (x : G.lie) : G.lie →ₗ[K] G.lie :=
  let d := rootDenom g h c x
  let k := rootCoeff g h b x
  (d^2)^2 • Sh + (d^2*(d*k)) • ((Top).comp Sh)

theorem corrected_origin : correctedRoot g h 1 0 0 = Fₐ := by
  simp only [correctedRoot,rootDenom_zero,rootCoeff_zero,one_pow,one_smul,
    mul_zero,zero_smul,add_zero,low_origin]

theorem correctedEq_origin : correctedEq g h 1 0 0 = Sh := by
  simp only [correctedEq,rootDenom_zero,rootCoeff_zero,one_pow,one_smul,
    mul_zero,zero_smul,add_zero]

omit [IsAlgClosed K] in
theorem two_axis_square (A B X Y H : G.lie) (d k : K)
    (hA : G.rsq A = X + k • H) (hB : G.rsq B = 0) (hab : G.model.ad A B = Y + d • H) :
    G.rsq (d^2 • A + (d*k) • B) = (d^2)^2 • X + (d^2*(d*k)) • Y := by
  rw [lie_square_sum,lie_square_smul,lie_square_smul,hA,hB,smul_zero,add_zero,
    G.model.ad_symm,map_smul,G.model.ad_symm _ A,map_smul,smul_smul,hab,
    smul_add,smul_add,add_add_add_comm,smul_smul,smul_smul,
    show d^2*(d*k)*d = (d^2)^2*k by ring,twice K,add_zero]

include ht red in
theorem corrected_square (c b : K) (hu : u ∈ d.flatSpace a) (hb : b • Hₐ = 0) :
    G.rsq (correctedRoot g h c b u) = correctedEq g h c b u (omitCoroot (αr) (G.rsq u)) :=
  two_axis_square _ _ _ _ Hₐ _ _ (rootCoeff_eq g h ht red b c hu hb)
    (low_compare g h ht red c hu).2 (rootBracket_eq g h ht red c hu)


end PhaseTwo.Rep
