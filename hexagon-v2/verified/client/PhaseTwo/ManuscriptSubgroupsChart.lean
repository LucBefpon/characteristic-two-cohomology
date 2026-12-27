import PhaseTwo.ManuscriptSubgroupsOrders

/-! # Corollary 10.3, a polynomial inverse on the whole upper subgroup -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Field L] [Algebra K L] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r p : ℕ} {T : G.Torus r} {η : F.Y}

open PhaseTwo.ManuscriptSpringer.Frame
open PhaseTwo.ManuscriptSpringer (atPoint)
variable [Infinite K] {ι : Type} [Fintype ι] {e : Frame F η ι}
  {n : ℕ} {w v : Patch G ι}

/- Retain separation in the successive approximations of
ManuscriptSpringerApprox. -/

def Precise (e : Frame F η ι) (n : ℕ) : Prop :=
  ∃ (w : Patch G ι) (a : ι → A), e.Word (e.cut n) w ∧ Separates e n w ∧
    ∀ x ∈ F.T.rising η, OrderAt η n ((atPoint w (fun i => x.eval (a i)))⁻¹ * x)

theorem precise_first (e : Frame F η ι) : Precise e 1 := by
  have he : e.cut 1 = ∅ := by
    ext i
    simp only [cut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact not_lt.mpr (e.positive i)
  refine ⟨1,0,by rw [he]; exact Word.one e,?_,fun x hx => ?_⟩
  · intro _ _ _ _ hi;rw [he] at hi;exact (Finset.notMem_empty _ hi).elim
  rw [ManuscriptSpringer.atPoint,map_one,inv_one,one_mul]
  exact ⟨hx,fun _ _ hi hj => (Nat.not_lt_of_ge hi hj).elim⟩

theorem Precise.step (h : Precise e n) (hn : 0 < n) : Precise e (n+1) := by
  obtain ⟨w,a,hw,hs,ha⟩ := h
  obtain ⟨v,hv⟩ := e.word (e.layer n)
  let y := (Point.extend (MvPolynomial.aeval a) w)⁻¹ * G.generic
  obtain ⟨b,hb⟩ := e.read hn hv y
  let c (i : ι) := if e.degree i < n then a i else b i
  refine ⟨w*v,c,by rw [cut_next]; exact hw.mul hv (e.cut_disjoint n),Separates.step hn hw hs hv,fun x hx => ?_⟩
  have he : Point.extend x.eval y = (atPoint w (fun i => x.eval (a i)))⁻¹ * x := by
    rw [show y = _ from rfl,map_mul,map_inv,substitute,extend_generic]
  have hu := hb x (he.symm ▸ ha x hx)
  rw [he] at hu
  have h₁ : atPoint w (fun i => x.eval (c i)) = atPoint w (fun i => x.eval (a i)) :=
    hw.support _ _ (fun i hi => by rw [show c i = _ from ite_eq_left (Finset.mem_filter.mp hi).2])
  have h₂ : atPoint v (fun i => x.eval (c i)) = atPoint v (fun i => x.eval (b i)) :=
    hv.support _ _ (fun i hi => by rw [show c i = _ from
      ite_eq_right (not_lt_of_ge (Finset.mem_filter.mp hi).2.ge)])
  have ht (t : ι → K) : atPoint (w*v) t = atPoint w t * atPoint v t := map_mul _ _ _
  rwa [ht,h₁,h₂,mul_inv_rev,mul_assoc]

theorem chart (e : Frame F η ι) :
    ∃ c : e.Chart, ∀ t : ι → K, ∀ i, (atPoint c.patch t).eval (c.coord i) = t i := by
  obtain ⟨n,hn,hb⟩ := e.eventually
  have h : Precise e n := by
    clear hb
    change 1 ≤ n at hn
    induction n, hn using Nat.le_induction with
    | base => exact precise_first e
    | succ k hk ih => exact ih.step hk
  obtain ⟨w,a,hw,hs,ha⟩ := h
  have he : e.cut n = Finset.univ := Finset.filter_true_of_mem (fun i _ => hb i)
  have hw' : e.Word Finset.univ w := he ▸ hw
  refine ⟨⟨w,a,hw',fun x hx => inv_mul_eq_one.mp (e.enough hn hb (ha x hx))⟩,fun t i => ?_⟩
  exact hs _ t (ha _ (hw.mem t)) i (he.symm ▸ Finset.mem_univ i)

end
end PhaseTwo.ManuscriptSubgroups
