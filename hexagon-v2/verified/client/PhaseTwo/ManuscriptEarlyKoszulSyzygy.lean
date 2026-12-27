import PhaseTwo.ManuscriptEarlyKoszulLower

/-! # The first syzygy of a module with linear relations -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]
variable [Fintype I] {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]
variable {C : Type} [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C]

variable {M : Parts R B} {N : Parts R C} {p : B →ₗ[A] C}

theorem free_linear {W : Slots I} (R : RingParts K A I) (hW : W.Bound r) (n : ℕ) :
    Linear (free R W) n r := by
  intro j _ X Y f _ a ha x hx
  obtain ⟨hr,he⟩ := cycles_iff.mp hx
  let e (k : W.idx) : W.idx → A := Pi.single k 1
  let z (k : W.idx) (i : X.idx) := x i k
  have hsum : x = ∑ k, (fun i => z k i • e k) := by
    funext i k
    rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [e,z]
    · intro l _ hl
      rw [Pi.smul_apply,show e l k = 0 from Pi.single_eq_of_ne (Ne.symm hl) _,smul_zero]
  rw [hsum]
  refine Submodule.sum_mem _ fun k _ => Basic.mem
    (Basic.coeff (b := W.deg k) (by have := hW k;omega) ?_ ?_)
  · exact rows_single R.reg k (by rw [sub_self];exact R.unit)
  apply cycles_iff.mpr
  constructor
  · apply rows_iff.mpr
    intro i
    have hi : x i ∈ rows R.reg W (a-X.deg i) := rows_iff.mp hr i
    rw [sub_right_comm]
    exact rows_iff.mp hi k
  · have h := f.natural (LinearMap.proj (R := A) k) x
    rw [he] at h
    exact h

theorem Onto.down (hp : Onto M N p) (hM : Linear M n r) (hN : Linear N (n+1) r)
    (hs : ∀ m ≤ n, Next R m) : Linear (kpart M p) n (r+1) := by
  intro m hm Y Z g hg a ha y hy
  obtain ⟨X,f,hf,hc,hl,hi⟩ := hs m hm g hg
  have hst : Stage R (m+1) f := Stage.step hg hf hc hl hi
  obtain ⟨hrow,h₀⟩ := cycles_iff.mp hy
  obtain ⟨hr,hy'⟩ := krows_iff.mp hrow
  obtain ⟨x,hx,hxy⟩ := Leads.solve hl hg (hM m hm g hg) (by omega : (m:ℤ)+r < size a)
    (cycles_iff.mpr ⟨hr,h₀⟩)
  have hx' : p ∘ x ∈ cycles f N a :=
    cycles_iff.mpr ⟨hp.rows_mem hx,by rw [f.natural,hxy,hy']⟩
  obtain ⟨u,hu,he,ht⟩ := hp.lower hc (hN (m+1) (by omega) f hst a (by omega) hx')
  have hv : x-u ∈ rows (kpart M p) X a := by
    refine krows_iff.mpr ⟨Submodule.sub_mem _ hx hu,funext fun i => ?_⟩
    change p (x i - u i) = 0
    rw [map_sub,sub_eq_zero]
    exact (congrFun he i).symm
  have hz := Arrow.boundary hf hc hv
  rw [map_sub,hxy] at hz
  simpa only [sub_add_cancel] using Submodule.add_mem _ hz ht

end
end PhaseTwo.Manuscript.Koszul
