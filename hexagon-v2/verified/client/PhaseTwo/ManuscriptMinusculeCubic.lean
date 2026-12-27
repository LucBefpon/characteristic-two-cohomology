import PhaseTwo.ManuscriptMinusculeIdentify
import CharTwo.ExampleSpin

/-!
# The cubic from the partition formula generates the 56 classes of Example 11.9
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.DegreeTable
variable {ht : HasType d typeE7} (hp : Pinned p) (sc : SimplyConnected ht)

def e7cycle (hp : Pinned p) (sc : SimplyConnected ht) : G.polyD.cycles :=
  cycle hp (minuscule sc hp.red (sc.weightEquiv_omega 6) typeE7_omega7_isSelfDualMinuscule)
    (selfDual sc hp.red (sc.weightEquiv_omega 6) typeE7_omega7_isSelfDualMinuscule)

include hp sc

theorem cubic_identity : (e7cycle hp sc).val = realize hp ht (e7CubicQB K) :=
  (realize_part sc hp (sc.weightEquiv_omega 6) typeE7_omega7_isSelfDualMinuscule).symm

theorem num_terms : (partitions d (sc.omega 6)).card = 45 :=
  (Finset.card_equiv (roots hp.red ht).finsetCongr
    (member sc hp (sc.weightEquiv_omega 6) typeE7_omega7_isSelfDualMinuscule)).symm.trans
      e7_minPartSet_card_45.2.1

def cubic (hp : Pinned p) (sc : SimplyConnected ht) : ↥(G.FirstExtq 3) :=
  ⟨G.barExt (G.cupClass (e7cycle hp sc)), by
    have he := degree hp
      (minuscule sc hp.red (sc.weightEquiv_omega 6) typeE7_omega7_isSelfDualMinuscule)
      (selfDual sc hp.red (sc.weightEquiv_omega 6) typeE7_omega7_isSelfDualMinuscule)
    rw [sc.degree_omega hp.red,typeE7_fundDegree] at he
    exact he⟩

theorem example11_9 (rep : ↥(weylOrbit d (sc.omega 6)) → G.Point K)
    (hrep : ∀ μ, ∃ w ∈ d.reflections, F.Implements (rep μ) w ∧ w (sc.omega 6) = μ.val) :
    ∃ b : Module.Basis ↥(weylOrbit d (sc.omega 6)) K ↥(G.FirstExtq 3),
      ∀ μ, b μ = e7Ext3Action hp.red (rep μ) (cubic hp sc) := by
  let hm := minuscule sc hp.red (sc.weightEquiv_omega 6) typeE7_omega7_isSelfDualMinuscule
  let hΓ := selfDual sc hp.red (sc.weightEquiv_omega 6) typeE7_omega7_isSelfDualMinuscule
  exact e7_ext3_weyl_translates_basis hp.red sc _ (fun h =>
    nonzero hp hm hΓ (congrArg Subtype.val h)) (weight hp hm hΓ) rep hrep

end
end PhaseTwo.ManuscriptMinuscule
