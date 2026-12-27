import PhaseTwo.ManuscriptEarlyKoszulBasis
import PhaseTwo.ManuscriptEarlyKoszulSyzygy

/-! # Choice of a homogeneous free presentation -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {M : Parts R B}

theorem Generated.onto (h : Generated M r) : Onto (free R (bases M r)) M (present M r) where
  mem := present_mem M r
  lift := by
    intro a x hx
    let P := (free R (bases M r) a).map ((present M r).restrictScalars K)
    suffices M a ≤ P from this hx
    refine (h a).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨b,c,y,hb,hc,hy,rfl⟩
    change c • y ∈ P
    by_cases hn : y = 0
    · rw [hn,smul_zero];exact P.zero_mem
    let j : labels I r := ⟨b,(mem_labels r).mpr ⟨M.pos hy hn,hb⟩⟩
    let t : M b := ⟨y,hy⟩
    let v := family M b
    have he := congrArg (M b).subtype (v.sum_repr t)
    rw [map_sum] at he
    change c • (M b).subtype t ∈ P
    rw [← he,Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    let k : (bases M r).idx := ⟨j,i⟩
    have hv : (M b).subtype (v i) = gen M r k := rfl
    rw [map_smul,hv,smul_comm]
    exact P.smul_mem _ ⟨Pi.single k c,rows_single _ _ hc,present_single M r k c⟩

theorem Generated.syzygy (h : Linear M (n+1) r) (hs : ∀ m ≤ n, Next R m) :
    Linear (kpart (free R (bases M r)) (present M r)) n (r+1) :=
  h.generated.onto.down (free_linear R (bases_bound M r) n) h hs

end
end PhaseTwo.Manuscript.Koszul
