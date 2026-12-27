import RealizationMaximal
import RealizationContractingWeight
import RealizationObstruction
import RealizationContracted
import CharTwo.VertexTorusTransport

/-! # Borel maximality and equality of the positive tangent roots -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B]
  {H : AffineGroup L B} {r : ℕ} {T : H.Torus r} {η : Lattice r}

theorem solvable_half [IsAlgClosed L] [Algebra.FiniteType L B] (T : H.Torus r) (η : Lattice r) :
    H.SolvableConnected (T.half η) :=
  ⟨T.half_closed η,T.half_connected η,Realization.normalizedSolvable (T.rising_normal η)
    T.solvable_range.2.2 (Realization.contractedSolvable T η)⟩

theorem maximal_overgroup_of_sign [Infinite L] [Algebra.FiniteType L B]
    (hm : ∀ g : H.Point L, ∃ p ∈ T.half η, ∃ x ∈ T.half η, p⁻¹*g*x ∈ T.half (-η))
    (hs : ∀ J : Subgroup (H.Point L), Group.IsSolvable J → T.half η ≤ J →
      ∀ (a : Lattice r) (v : H.lie), a ≠ 0 → v ∈ subgroupLie J → v ≠ 0 →
        T.Weight a v → 0 < Lattice.pair a η)
    (J : Subgroup (H.Point L)) (hJ : Group.IsSolvable J) (hle : T.half η ≤ J) :
    J = T.half η := by
  refine le_antisymm ?_ hle
  have ht := (T.torus_half η).trans hle
  have trivial (x : H.Point L) (hx : x ∈ J) (hr : x ∈ T.rising (-η)) : x = 1 := by
    by_contra hn
    obtain ⟨a,v,hp,hv,hne,hw⟩ := contracting_weight ht hx hr hn
    rw [Torus.reverse_pair] at hp
    have ha : a ≠ 0 := fun h => by rw [h,zero_pair] at hp;omega
    have hh := hs J hJ hle a v ha hv hne hw
    omega
  intro g hg
  obtain ⟨p,hp,x,hx,hq⟩ := hm g
  have hj := J.mul_mem (J.mul_mem (J.inv_mem (hle hp)) hg) (hle hx)
  obtain ⟨t,hT,u,hu,he⟩ := T.half_mem.mp hq
  have hj' := (J.mul_mem_cancel_left (ht hT)).mp (he.symm ▸ hj)
  rw [trivial u hj' hu,mul_one] at he
  have hm' : p⁻¹*g*x ∈ T.half η := he ▸ T.torus_half _ hT
  exact ((T.half η).mul_mem_cancel_left ((T.half η).inv_mem hp)).mp
    (((T.half η).mul_mem_cancel_right hx).mp hm')

namespace Operators
open MatrixHull
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {M : Type} [CharZero L] [IsAlgClosed L]
  [AddCommGroup M] [Module L M] [Module.Finite L M] (S : Operators d L M)

theorem maximal_overgroup (hs : d.RootSupport) (hd : d.NoDouble)
    (J : Subgroup (S.algebraic.Point L)) (hJ : Group.IsSolvable J)
    (hle : S.T.half d.twiceRho ≤ J) : J = S.T.half d.twiceRho := by
  let := finiteType S.group
  refine maximal_overgroup_of_sign (S.move hs.positive) ?_ J hJ hle
  intro P hP hp a v ha hv hn hw
  exact hs.positive _ (S.overgroup_positive hs hd hP ((S.T.rising_half _).trans hp) hv hn ha hw)

theorem borel (hs : d.RootSupport) (hd : d.NoDouble) :
    S.algebraic.Borel (S.T.half d.twiceRho) := by
  let := finiteType S.group
  exact ⟨solvable_half S.T _,fun J h => S.maximal_overgroup hs hd J h.2.2⟩

theorem positive_iff (hs : d.RootSupport) (hd : d.NoDouble) (a : F.P) :
    a ∈ d.roots ↔ a ≠ 0 ∧ ∃ v ∈ subgroupLie (S.T.half d.twiceRho),
      v ≠ 0 ∧ S.T.Weight a v := by
  constructor
  · intro ha
    obtain ⟨v,hv,hn,hw⟩ := S.realize_root hs hd ha
    exact ⟨((d.positive _).mp ha).1,v,Hull.lie_le (S.T.rising_half _) hv,hn,hw⟩
  rintro ⟨ha,v,hv,hn,hw⟩
  exact S.overgroup_positive hs hd (S.borel hs hd).1.2.2 (S.T.rising_half _) hv hn ha hw

#print axioms maximal_overgroup
#print axioms borel
#print axioms positive_iff
end Operators
end PhaseTwo.Manuscript.Forms.Construction
