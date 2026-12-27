import PhaseTwo.ManuscriptEarlySpecialMiddleProduce

/-! # The actual cohomology image generated over squares by the middle minors -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Spin
open PhaseTwo.Manuscript.Hull
variable {s : ℕ} (h : 2*s = n+1)

def middleSet (h : 2*s = n+1) : Set (N K n) :=
  {f | ∃ (a : Finset (I n)) (ha : a.card = s), f = middle K h ha}

def readPreimage (P : Subalgebra K (N K n)) : Subalgebra K (Cup K n) where
  carrier := {x | readCup K n x ∈ P}
  algebraMap_mem' c := by
    change readCup K n (algebraMap K (Cup K n) c) ∈ P
    rw [Algebra.algebraMap_eq_smul_one,readCup_smul,map_one]
    exact P.smul_mem P.one_mem _
  zero_mem' := by change readCup K n 0 ∈ P;rw [map_zero];exact P.zero_mem
  one_mem' := by change readCup K n 1 ∈ P;rw [map_one];exact P.one_mem
  add_mem' {x y} hx hy := by change readCup K n (x+y) ∈ P;rw [map_add];exact P.add_mem hx hy
  mul_mem' {x y} hx hy := by change readCup K n (x*y) ∈ P;rw [map_mul];exact P.mul_mem hx hy

omit [IsAlgClosed K] [NeZero n] in
theorem readCup_range (z : N K n) :
    z ∈ (group K n).evalH.range ↔ ∃ x, readCup K n x = z :=
  ⟨fun ⟨x,hx⟩ => ⟨Untwist.of K _ x,hx⟩,fun ⟨x,hx⟩ => ⟨Untwist.val x,hx⟩⟩

theorem read_permuted (σ : Equiv.Perm (I n)) :
    readCup K n ((onCup K n).act (permPt K σ) (middleLift K h)) ∈ middleSet K h := by
  rw [readCup_act,read_middle]
  exact permuted_middle K h σ

theorem middle_ring :
    (group K n).evalH.range = squares K (N K n) ⊔ Algebra.adjoin K (middleSet K h) := by
  apply le_antisymm
  · let P := squares K (N K n) ⊔ Algebra.adjoin K (middleSet K h)
    have ht : readPreimage K P = ⊤ := by
      refine generated K h (fun z => ?_) (fun σ => ?_)
      · change readCup K n (sq K n z) ∈ P
        rw [read_square]
        exact le_sup_left (a := squares K (N K n)) (b := Algebra.adjoin K (middleSet K h)) (sq_mem K _)
      exact le_sup_right (a := squares K (N K n)) (b := Algebra.adjoin K (middleSet K h))
        (Algebra.subset_adjoin (read_permuted K h σ))
    intro z hz
    obtain ⟨x,rfl⟩ := (readCup_range K z).mp hz
    change x ∈ readPreimage K P
    rw [ht];trivial
  refine sup_le ?_ (Algebra.adjoin_le ?_)
  · intro z hz
    obtain ⟨x,rfl⟩ := (mem_squares_iff z).mp hz
    exact (readCup_range K _).mpr ⟨sq K n x,read_square K x⟩
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨σ,hσ⟩ := middle_permuted K h ha
  exact (readCup_range K _).mpr ⟨(onCup K n).act (permPt K σ) (middleLift K h),by
    rw [readCup_act,read_middle,hσ]⟩

end
end PhaseTwo.Manuscript.Special
