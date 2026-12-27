import PhaseTwo.ManuscriptDegreesOdd
import CharTwo.DegreeTableClassical

/-! # The classical first odd degrees and exclusions -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.DegreeTable
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : ℕ} {R : CartanSystem n} {ht : HasType d R}
    (red : G.Reductive) (sc : SimplyConnected ht)

theorem type_A (red : G.Reductive) {t : HasType d (typeA n)} (s : SimplyConnected t) :
    if n % 4 = 1 then FirstOdd G (2 * (n / 4) + 1) else OnlyEven G := by
  split
  · rename_i hn
    let i : Fin n := ⟨n/2, by omega⟩
    have hi : (typeA n).opp i = i := Fin.ext (by rw [typeA_opp]; dsimp [i]; omega)
    refine first_of_min red s ⟨n/4,by omega⟩ hi ?_ ?_
    · rw [typeA_fundDegree]
      dsimp [i]
      omega
    intro j hj _
    have hh := (typeA_opp n j).symm.trans (congrArg Fin.val hj)
    rw [typeA_fundDegree]
    omega
  rename_i hn
  apply even_of_fixed red s
  intro j hj
  have hh := (typeA_opp n j).symm.trans (congrArg Fin.val hj)
  rw [typeA_fundDegree,Int.even_iff]
  omega

theorem type_B (red : G.Reductive) {t : HasType d (typeB n)} (s : SimplyConnected t) :
    if n % 4 = 1 ∨ n % 4 = 2 then FirstOdd G (2 * (n / 4) + 1) else OnlyEven G := by
  split
  · rename_i hn
    let i : Fin n := ⟨n-1,by omega⟩
    refine first_of_min red s ⟨n/4,by omega⟩ (typeB_opp n i) ?_ ?_
    · rw [typeB_fundDegree]
      dsimp [i]
      split <;> omega
    intro j _ ho
    have hm := Int.not_even_iff_odd.mpr ho
    rw [Int.even_iff,typeB_fundDegree] at hm
    rw [typeB_fundDegree]
    split <;> omega
  rename_i hn
  apply even_of_fixed red s
  intro j _
  rw [typeB_fundDegree,Int.even_iff]
  split <;> omega

theorem type_C (red : G.Reductive) (hn : 0 < n)
    {t : HasType d (typeC n)} (s : SimplyConnected t) : FirstOdd G 1 := by
  refine first_of_min red s ⟨0,rfl⟩ (typeC_opp n ⟨0,hn⟩) ?_ ?_
  · rw [typeC_fundDegree]
    rfl
  intro i _ _
  rw [typeC_fundDegree]
  omega

theorem type_D (red : G.Reductive) {hn : 3 ≤ n}
    {t : HasType d (typeD n hn)} (s : SimplyConnected t) :
    if n % 4 = 2 then FirstOdd G (2 * (n / 4) + 1) else OnlyEven G := by
  obtain ⟨_,he,ho⟩ := typeD_opp n hn
  split
  · rename_i hn'
    let i : Fin n := ⟨n-1,by omega⟩
    refine first_of_min red s ⟨n/4,by omega⟩ (he (Nat.even_iff.mpr (by omega)) i) ?_ ?_
    · rw [typeD_fundDegree]
      dsimp [i]
      split <;> omega
    intro j _ hodd
    have hm := Int.not_even_iff_odd.mpr hodd
    rw [Int.even_iff,typeD_fundDegree] at hm
    rw [typeD_fundDegree]
    split <;> omega
  rename_i hn'
  apply even_of_fixed red s
  intro j hj
  rw [typeD_fundDegree,Int.even_iff]
  split
  · omega
  rename_i hspin
  by_cases hv : n % 2 = 0
  · omega
  obtain ⟨h₁,h₂⟩ := ho (Nat.odd_iff.mpr (by omega))
  rcases (show j = ⟨n-2,by omega⟩ ∨ j = ⟨n-1,by omega⟩ by
    rcases (show j.val = n-2 ∨ j.val = n-1 by omega) with h|h
    · exact Or.inl (Fin.ext h)
    exact Or.inr (Fin.ext h)) with hx|hx
  · rw [hx,h₁] at hj
    have h := congrArg Fin.val hj
    dsimp at h
    omega
  rw [hx,h₂] at hj
  have h := congrArg Fin.val hj
  dsimp at h
  omega

end
end PhaseTwo.ManuscriptDegrees
