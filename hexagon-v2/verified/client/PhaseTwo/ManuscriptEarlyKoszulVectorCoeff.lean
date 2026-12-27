import PhaseTwo.ManuscriptEarlyKoszulVector
import PhaseTwo.ManuscriptEarlyKoszulCoeff

/-! # Matrix contraction preserves decomposable relations -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

variable {U V W : Slots I} {S T : RingParts K A I}
variable {J : Type} [Fintype J]

variable {σ : Expand S R J} {N : Parts S A} {M : Parts R A}
  {k : Arrow S U V}

def Expand.column (σ : Expand S R J) (i : J) : Vector σ S.reg R.reg where
  val x := σ.mat x i
  zero := σ.zero i
  mem hx := σ.mem hx i
  add hx hy := σ.add hx hy i
  mul {a b x y} hx hy j := by
    rw [mul_comm,σ.mul hy hx]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype I] in
theorem Arrow.cycle_map {t : Arrow R V Y} {v : Arrow R U X} {l : Arrow R U V}
    (h : f.comp v = t.comp l) {x : U.idx → A} (hx : x ∈ cycles l M a) :
    v.act A x ∈ cycles f M a := by
  obtain ⟨hx,he⟩ := cycles_iff.mp hx
  refine cycles_iff.mpr ⟨v.graded hx,?_⟩
  rw [← Arrow.comp_act,h,Arrow.comp_act,he,map_zero]

theorem Vector.trivial (τ : Vector σ N M) (hk : Stage S n k)
    {t : Arrow R (layers V J) Y} {v : Arrow R (layers U J) X}
    (h : f.comp v = t.comp (σ.arrow k)) {x : U.idx → A} (hx : x ∈ trivialCycles k N a) :
    v.act A (τ.map x) ∈ trivialCycles f M a := by
  let P (x : U.idx → A) := x ∈ rows N U a ∧ v.act A (τ.map x) ∈ trivialCycles f M a
  suffices P x from this.2
  apply hk.trivial_induction (P := P) _ _ _ hx
  · exact ⟨Submodule.zero_mem _,by rw [τ.map_zero,_root_.map_zero];exact Submodule.zero_mem _⟩
  · intro x y hx hy
    exact ⟨Submodule.add_mem _ hx.1 hy.1,by
      rw [τ.map_add hx.1 hy.1,_root_.map_add];exact Submodule.add_mem _ hx.2 hy.2⟩
  · intro b hb z hz y hy
    refine ⟨rows_iff.mpr fun i => ?_,?_⟩
    · rw [Pi.smul_apply,smul_eq_mul,mul_comm]
      exact N.mul_at (rows_iff.mp (cycles_iff.mp hy).1 i) hz (by abel)
    · have he : τ.map (z • y) = ∑ j, (τ.val z j) • (σ.column j).map y := by
        funext i
        rw [Finset.sum_apply]
        change τ.val (z * y i.1) i.2 =
          ∑ j, τ.val z j * σ.mat (y i.1) j i.2
        rw [mul_comm,τ.mul (rows_iff.mp (cycles_iff.mp hy).1 i.1) hz]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [he,map_sum]
      apply Submodule.sum_mem
      intro j _
      have hc := Arrow.cycle_map h ((σ.column j).cycle hy)
      rw [map_smul]
      have ht := Basic.mem (Basic.coeff hb (τ.mem hz j) hc)
      convert ht using 1
      funext i
      exact mul_comm _ _

end
end PhaseTwo.Manuscript.Koszul
