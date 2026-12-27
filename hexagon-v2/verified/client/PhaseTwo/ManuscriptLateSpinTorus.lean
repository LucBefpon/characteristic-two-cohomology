import PhaseTwo.ManuscriptLateSpinSquare

/-! # Corollaries 12.4 and 12.5, lifting the diagonal by long coroots -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

abbrev torusLie (F : G.Flag) := subgroupLie F.T.τ.range

def δ (i j : Fin n) : K := if j = i then 1 else 0

omit [IsAlgClosed K] in
theorem signAt_cast (a : Slot n) (i : Fin n) : (signAt a i : K) = δ a.1 i := by
  by_cases h : a.1 = i
  · rw [signAt,ite_eq_left h,δ,ite_eq_left h.symm]
    split <;> simp [CharTwo.neg_eq]
  simp [signAt,h,δ,Ne.symm h]

theorem toral_positive (hab : a.1 ≠ b.1) (ha : M.c.weight a + M.c.weight b ∈ d.roots) :
    ∃ x : torusLie F, M.t x = (if a.2 = b.2 then 1 else 0) ∧
      ∀ j, F.T.dChar (M.c.u j) x = δ a.1 j + δ b.1 j := by
  let r := M.p.root _ ha
  refine ⟨⟨_,r.coroot_mem⟩,?_,fun j => ?_⟩
  · change M.t r.corootTangent = _
    rw [M.t_toral r.coroot_mem,r.coroot_pair,M.c.long_character hab ha]
    split
    · exact sign_cast _
    exact Int.cast_zero
  change F.T.dChar (M.c.u j) r.corootTangent = _
  rw [r.coroot_pair,M.c.long_pair hab ha,Int.cast_add,signAt_cast,signAt_cast]

theorem toral_pair (hab : a.1 ≠ b.1) :
    ∃ x : torusLie F, M.t x = (if a.2 = b.2 then 1 else 0) ∧
      ∀ j, F.T.dChar (M.c.u j) x = δ a.1 j + δ b.1 j := by
  have hs := M.c.all_long M.rank.support hab
  rcases (d.mem_signedRoots _).mp hs with ha|ha
  · exact M.toral_positive hab ha
  rw [neg_add,← M.c.weight_mate,← M.c.weight_mate] at ha
  have hiff : (!a.2) = (!b.2) ↔ a.2 = b.2 := by cases a.2 <;> cases b.2 <;> decide
  simpa only [mate,hiff] using M.toral_positive (a := mate a) (b := mate b) hab ha

abbrev L := last M.c.size

theorem toral_delta (i : Fin n) :
    ∃ x : torusLie F, M.t x = 0 ∧
      ∀ j, F.T.dChar (M.c.u j) x = δ i j + δ M.L j := by
  by_cases h : i = M.L
  · exact ⟨0,by simp,fun j => by simp [h,CharTwo.add_self_eq_zero]⟩
  exact M.toral_pair (a := e i) (b := f M.L) h

theorem toral_extra :
    ∃ x : torusLie F, M.t x = 1 ∧ ∀ j, F.T.dChar (M.c.u j) x = 0 := by
  let i := prev M.c.size
  have hi := prev_last M.c.size
  have hn : i ≠ M.L := by unfold i L; omega
  obtain ⟨x,hx,hx'⟩ := M.toral_pair (a := e i) (b := e M.L) hn
  obtain ⟨y,hy,hy'⟩ := M.toral_delta i
  refine ⟨x+y,?_,fun j => ?_⟩
  · rw [Submodule.coe_add,map_add,hx,hy,add_zero,ite_eq_left rfl]
  rw [Submodule.coe_add,map_add,hx',hy']
  exact CharTwo.add_self_eq_zero _

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
