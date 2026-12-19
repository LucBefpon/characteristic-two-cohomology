import CharTwo.VertexRegular
import CharTwo.VertexParameters

/-!
# A graded regular sequence gives free polynomial coordinates

A homogeneous basis of the quotient by degree-two parameters lifts to a
basis over the polynomial ring on those parameters. Surjectivity is a
degree induction on homogeneous elements. Injectivity is the regular
sequence calculation in `VertexRegular`.
-/

noncomputable section
namespace CharTwo.Vertex.Regular

open MvPolynomial
set_option autoImplicit false

variable {σ ι K B R : Type} [Field K] [CommRing R]
    {κ : K →+* R} {r : σ → R} {H : ℤ → R → Prop} {p q : ℤ}

/-- An elementary presentation of a positive grading by its projections. -/
structure Grading (κ : K →+* R) (H : ℤ → R → Prop) where
  proj : ℤ → R →+ R
  homogeneous (q : ℤ) (x : R) : H q (proj q x)
  on_pure {q x} : H q x → ∀ p, proj p x = if p = q then x else 0
  decompose (x : R) : ∃ T : Finset ℤ, ∑ q ∈ T, proj q x = x
  multiply {p q x y} : H p x → H q y → H (p+q) (x*y)
  scalar (c : K) : H 0 (κ c)
  positive {q x} : q < 0 → H q x → x = 0

theorem Grading.fixed (G : Grading κ H) {x : R} (hx : H q x) : G.proj q x = x :=
  (G.on_pure hx q).trans (ite_eq_left rfl)

theorem Grading.times (G : Grading κ H) {x : R} (hx : H p x) (q : ℤ) (y : R) :
    G.proj q (x*y) = x * G.proj (q-p) y := by
  obtain ⟨T,hT⟩ := G.decompose y
  rw [← hT,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [G.on_pure (G.multiply hx (G.homogeneous k y)),G.on_pure (G.homogeneous k y)]
  by_cases h : q = p+k
  · rw [ite_eq_left h,ite_eq_left (by omega)]
  rw [ite_eq_right h,ite_eq_right (by omega),mul_zero]

/-- Homogeneous vectors in a free polynomial module with shifts `w`. -/
def Weighted (w : B → ℕ) (q : ℤ) (f : B → Poly σ K) : Prop :=
  ∀ b a, (f b).coeff a ≠ 0 → 2 * ((Finsupp.degree a : ℕ) : ℤ) + w b = q

namespace Weighted

variable {w : B → ℕ} {f g : B → Poly σ K}

theorem zero (w : B → ℕ) (q : ℤ) : Weighted w q (0 : B → Poly σ K) :=
  fun _ _ h => (h rfl).elim

theorem add (hf : Weighted w q f) (hg : Weighted w q g) : Weighted w q (f+g) := by
  intro b a ha
  by_cases he : (f b).coeff a = 0
  · apply hg b a
    simpa only [Pi.add_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,he,zero_add] using ha
  exact hf b a he

theorem sum {α : Type} {S : Finset α} {u : α → B → Poly σ K}
    (hu : ∀ i ∈ S, Weighted w q (u i)) : Weighted w q (∑ i ∈ S, u i) := by
  intro b a ha
  by_contra h
  apply ha
  rw [Finset.sum_apply,coeff_sum]
  exact Finset.sum_eq_zero fun i hi => by_contra fun hn => h (hu i hi b a hn)

theorem variable_mul (hf : Weighted w (q-2) f) (i : σ) :
    Weighted w q (fun b => X i * f b) := by
  classical
  intro b a ha
  have hle : Finsupp.single i 1 ≤ a := by
    rw [coeff_X_mul'] at ha
    have : i ∈ a.support := by
      by_contra h
      exact ha (ite_eq_right h)
    have := Finsupp.mem_support_iff.mp this
    exact Finsupp.single_le_iff.mpr (by omega)
  obtain ⟨u,hu⟩ := exists_add_of_le hle
  rw [hu,coeff_X_mul] at ha
  rw [hu,map_add,Finsupp.degree_single]
  have := hf b u ha
  omega

theorem constants (w : B → ℕ) (q : ℤ) (c : B → K) :
    Weighted w q (fun b => (C (if q = (w b : ℤ) then c b else 0) : Poly σ K)) := by
  classical
  intro b a ha
  by_cases h : q = (w b : ℤ)
  · have hz : a = 0 := by
      by_contra hne
      apply ha
      rw [coeff_C,ite_eq_right (Ne.symm hne)]
    rw [hz,map_zero,Nat.cast_zero,mul_zero,zero_add,h]
  exact (ha (by simp only [ite_eq_right h,map_zero];rfl)).elim

end Weighted

variable [Fintype σ]

theorem generated_sum {x : R} (hx : x ∈ generated r Finset.univ) :
    ∃ a : σ → R, x = ∑ i, r i * a i := by
  classical
  change x ∈ Submodule.span R (r '' ((Finset.univ : Finset σ) : Set σ)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,_,rfl⟩ := hx
    exact ⟨fun j => if j = i then 1 else 0,by simp [mul_ite]⟩
  | zero => exact ⟨fun _ => 0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]⟩
  | smul z x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    refine ⟨fun i => z*a i,?_⟩
    rw [smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype B]

/-- Homogeneous lifts of a basis of the quotient ring as a vector space.
The shift bound is an explicit statement about the residue algebra. -/
structure ResidueBasis (κ : K →+* R) (r : σ → R) (H : ℤ → R → Prop) (B : Type)
    [Fintype B] where
  gen : B → R
  weight : B → ℕ
  bound (b) : weight b ≤ Fintype.card σ
  graded (b) : H (weight b) (gen b)
  independent : Independent κ r gen
  span (x : R) : ∃ c : B → K, x - (∑ b, κ (c b) * gen b) ∈ generated r Finset.univ

namespace ResidueBasis
variable (A : ResidueBasis κ r H B) (G : Grading κ H) (hr : ∀ i : σ, H 2 (r i))
include G hr

theorem decompose {x : R} (hx : H q x) :
    ∃ (c : B → K) (a : σ → R), (∀ i, H (q-2) (a i)) ∧
      x = (∑ b, κ (if q = (A.weight b : ℤ) then c b else 0) * A.gen b) + ∑ i, r i * a i := by
  obtain ⟨c,hc⟩ := A.span x
  obtain ⟨a,ha⟩ := generated_sum hc
  refine ⟨c,(fun i => G.proj (q-2) (a i)),fun i => G.homogeneous _ _,?_⟩
  have he := congrArg (G.proj q) ha
  rw [map_sub,G.fixed hx,map_sum,map_sum] at he
  rw [sub_eq_iff_eq_add'.mp he]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    have ht := G.multiply (G.scalar (c b)) (A.graded b)
    rw [zero_add] at ht
    rw [G.on_pure ht]
    split <;> simp
  exact Finset.sum_congr rfl fun i _ => G.times (hr i) _ _

theorem homogeneous_rep (x : R) (hx : H q x) :
    ∃ f, Weighted A.weight q f ∧ combine κ r A.gen f = x := by
  suffices h : ∀ n : ℕ, ∀ q : ℤ, q < n → ∀ x, H q x →
      ∃ f, Weighted A.weight q f ∧ combine κ r A.gen f = x from
    h (q.toNat+1) q (by omega) _ hx
  intro n
  induction n with
  | zero =>
    intro q hq y hy
    exact ⟨0,Weighted.zero _ _,(map_zero _).trans (G.positive (by omega) hy).symm⟩
  | succ n ih =>
    intro q hq y hy
    obtain ⟨c,a,ha,he⟩ := A.decompose G hr hy
    obtain ⟨u,hu⟩ := Classical.axiomOfChoice fun i => ih (q-2) (by omega) (a i) (ha i)
    let v : B → Poly σ K := fun b => C (if q = (A.weight b : ℤ) then c b else 0)
    let b : σ → B → Poly σ K := fun i j => X i * u i j
    refine ⟨v+∑ i, b i, (Weighted.constants _ _ _).add
      (Weighted.sum fun i _ => (hu i).1.variable_mul i),?_⟩
    rw [map_add,map_sum,he]
    congr 1
    · exact combine_C κ r A.gen (fun b => if q = (A.weight b : ℤ) then c b else 0)
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold b
    rw [combine_X,(hu i).2]

theorem surjective : Function.Surjective (combine κ r A.gen) := by
  intro x
  obtain ⟨T,hT⟩ := G.decompose x
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice fun q => A.homogeneous_rep G hr _ (G.homogeneous q x)
  exact ⟨∑ q ∈ T, f q,by rw [map_sum,← hT]; exact Finset.sum_congr rfl fun q _ => (hf q).2⟩

end ResidueBasis

/-- A homogeneous basis modulo the regular sequence produces the
coordinate equivalence required by the Koszul calculation. -/
def parameters [DecidableEq ι] (v : ι → R) (J : Finset ι) (G : Grading κ H)
    (hv : ∀ i : ↥J, H 2 (v i)) (hreg : Chain (fun i : ↥J => v i) ∅)
    (A : ResidueBasis κ (fun i : ↥J => v i) H B) :
    Stage.Parameters K B v H J :=
  let f := combine κ (fun i : ↥J => v i) A.gen
  let E := AddEquiv.ofBijective f
    ⟨hreg.combine_injective A.independent,A.surjective G hv⟩
  { coord := E.symm
    weight := A.weight
    bound := fun b => by simpa only [Fintype.card_coe] using A.bound b
    times := by
      intro i x b
      have hh : E.symm (v i * x) = fun j => X i * E.symm x j := by
        apply E.symm_apply_eq.mpr
        change _ = f (fun j => X i * E.symm x j)
        unfold f
        rw [combine_X]
        exact congrArg (v i * ·) (E.apply_symm_apply x).symm
      exact congrFun hh b
    graded := by
      intro q x hx
      obtain ⟨a,ha,he⟩ := A.homogeneous_rep G hv x hx
      have hh : E.symm x = a := E.symm_apply_eq.mpr he.symm
      rw [hh]
      exact ha }

end CharTwo.Vertex.Regular
