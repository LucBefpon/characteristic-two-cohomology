import PhaseTwo.ManuscriptEarlyKoszulErase

/-! # A homogeneous denominator for all twists in a given multidegree -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

variable {ε : A →ₐ[K] K} {t : Finset X.idx} {i : X.idx}

def Kills (S : Series d R) (q : d.SectionData) (f : Arrow R X Y) (a : D I)
    (ν : F.P) (u : A) : Prop :=
  ∀ μ, ∀ x ∈ cycles f (S.twist q μ) a, u • x ∈ good d f a (ν+μ)

variable [IsDomain A]

theorem CanLift.denominator (S : Series d R) (q : d.SectionData) (h : CanLift d ε f a t) :
    ∃ (ν : F.P) (u : A), d.Dominant ν ∧ u ∈ d.inducedSpace ν ∧ ε u ≠ 0 ∧
      ∀ μ, ∀ x ∈ cycles f (S.twist q μ) a,
        Supported t x → u • x ∈ good d f a (ν+μ) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases hi : ∀ z, Supported t z → f.eval ε z = 0 → z = 0
    · refine ⟨0,1,dominant_zero _,inducedSpace_one,by simp,?_⟩
      intro μ x hx hs
      have he := scalar_inj ε (f.act A) (f.eval ε)
        (fun x => (f.eval_act ε x).symm) t hi hs (cycles_iff.mp hx).2
      rw [he,smul_zero]
      exact Submodule.zero_mem _
    push Not at hi
    obtain ⟨z,hs,hz,hn⟩ := hi
    obtain ⟨ν,y,c,hν,hy,ht,hc,he⟩ := h z hs hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hu : ε (y i) ≠ 0 := by
      have e : ε (y i) = c*z i := congrFun he i
      rw [e]
      exact mul_ne_zero hc hi
    have hd := cycle_support (good_le_cycles S q hy) i (fun h => hu (by rw [h,map_zero]))
    have he' := h.erase S q hν hy ht hu
    obtain ⟨θ,v,hθ,hv,hv',hk⟩ := ih (t.erase i)
      (Finset.erase_ssubset (by by_contra h;exact hi (hs i h))) he'
    refine ⟨_,v*y i,dominant_add hθ (dominant_add hν (S.dominant (sub_nonneg.mpr hd))),
      inducedSpace_mul hv (cycle_coord (good_le_cycles S q hy) i),?_,?_⟩
    · rw [map_mul];exact mul_ne_zero hv' hu
    intro μ x hx hs'
    have hr := hk _ _ (rem_cycle hy hx i) (rem_supported ht hs' i)
    unfold rem at hr
    rw [smul_sub] at hr
    rw [mul_smul,add_assoc θ]
    exact (Submodule.sub_mem_iff_left _ (good_mul hv (rem_second S q hy hx i))).mp hr

theorem Evaluates.denominator (S : Series d R) (q : d.SectionData)
    (h : Evaluates R ε) (hf : Stage R n f) (ha : (n:ℤ) < size a) :
    ∃ (ν : F.P) (u : A), d.Dominant ν ∧ u ∈ d.inducedSpace ν ∧ ε u ≠ 0 ∧
      Kills S q f a ν u := by
  let t := Finset.univ.filter fun i => X.deg i ≤ a
  have ht : CanLift d ε f a t := by
    intro z hz hc
    have hs (j) (hj : z j ≠ 0) : X.deg j ≤ a := by
      have hm := not_not.mp (mt (hz j) hj)
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨y,hy,he⟩ := h.lift hf ha hs hc
    refine ⟨0,y,1,dominant_zero _,?_,?_,one_ne_zero,by rw [one_smul,he]⟩
    · simpa only [one_smul] using basic_good (d := d) inducedSpace_one hy
    intro i hi
    exact Parts.of_neg (rows_iff.mp (cycles_iff.mp hy).1 i)
      (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_nonneg.mp h⟩))
  obtain ⟨ν,u,hν,hu,he,hk⟩ := ht.denominator S q
  refine ⟨ν,u,hν,hu,he,fun μ x hx => hk μ x hx ?_⟩
  intro i hi
  exact Classical.byContradiction fun hn => hi
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cycle_support hx i hn⟩)

end
end PhaseTwo.Manuscript.Koszul
