import PhaseTwo.ManuscriptEarlyKoszulCut

/-! # Construction of the next minimal differential -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

theorem Stage.reduces (hf : Stage R n f) (ht : At f (cut R.reg 0) n 1) :
    Reduces (cut (relation f) n) (n+1) := by
  intro a ha
  rw [cut_eq (by omega)]
  change cycles f R.reg a ≤ _
  rw [← cut_cycles hf.pure (by omega)]
  refine (ht a (by omega)).trans (Submodule.span_le.mpr ?_)
  rintro x (hx : Basic f (cut R.reg 0) a x)
  change x ∈ lowerSpan _ _ _
  cases hx with
  | @low b u y hb hu hy =>
    by_cases h : (n : ℤ) < size b
    · rw [cut_cycles hf.pure h] at hy
      exact Submodule.subset_span ⟨b,u,y,hb,hu,by rw [cut_eq h];exact hy,rfl⟩
    · have he : y = 0 := by
        funext i
        by_contra hn
        have hm := cut_pos (rows_iff.mp (cycles_iff.mp hy).1 i) hn
        rw [map_sub,hf.pure i] at hm
        omega
      rw [he,smul_zero]
      exact Submodule.zero_mem _
  | @coeff b v y hb hv hy =>
    by_cases hz : v = 0
    · subst v
      simp only [smul_zero]
      exact Submodule.zero_mem _
    have h₁ := cut_pos hv hz
    by_cases h : (n:ℤ) < size (a-b)
    · refine Submodule.subset_span ⟨a-b,v,y,by change size (a-b) < size a;rw [map_sub];omega,?_,?_,?_⟩
      · rw [sub_sub_cancel];exact cut_le _ _ _ hv
      · rw [cut_eq h];exact hy
      · exact funext fun _ => mul_comm _ _
    · have he := hf.small (by rw [map_sub] at h;omega) hy (le_of_not_gt h)
      rw [he]
      simp only [Pi.zero_apply,zero_smul]
      exact Submodule.zero_mem _

theorem next_of_linear (h : Linear (cut R.reg 0) n 1) : Next R n := by
  intro X Y f hf
  let M := cut (relation f) n
  have hgen : Generated M (n+1) := (hf.reduces (h n le_rfl f hf)).generated
  let Z := bases M (n+1)
  have hp : Z.Pure (n+1) := bases_pure fun _ _ hx hn => by have := cut_pos hx hn;omega
  have hc (i : Z.idx) : gen M (n+1) i ∈ cycles f R.reg (Z.deg i) :=
    cut_le _ _ _ (gen_mem M (n+1) i)
  let g : Arrow R Z X := ⟨gen M (n+1),fun i => (cycles_iff.mp (hc i)).1⟩
  have he (x : Z.idx → A) : g.act A x = present M (n+1) x := by
    funext j
    change (∑ i, g.col i j * x i) = (∑ i, x i • gen M (n+1) i) j
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨Z,g,hp,hc,?_,?_⟩
  · intro a ha y hy
    have hm : y ∈ M a := by rw [show M a = relation f a from cut_eq ha];exact hy
    obtain ⟨x,hx,e⟩ := hgen.onto.lift hm
    exact ⟨x,hx,(he x).trans e⟩
  · intro a ha x hx
    exact present_minimal hp (by omega) (cycles_iff.mp hx).1
      ((he x).symm.trans (cycles_iff.mp hx).2)

end
end PhaseTwo.Manuscript.Koszul
