import CharTwo.VertexKoszulPolynomial
import CharTwo.VertexDenominators

/-!
# Free polynomial coordinates and the Čech bound

Use some of the degree-two generators as parameters. The hypothesis in
this file is an explicit additive coordinate equivalence intertwining
multiplication by the parameters. It records the degree of each basis
element. The only numerical restriction is that these degrees are at most
the number of parameters. There is no Čech exactness hypothesis.
-/

noncomputable section
namespace CharTwo.Vertex.Stage

open MvPolynomial Cover

set_option autoImplicit false
variable {ι K B R : Type} [Field K] [CommRing R]

/-- Coordinates of a shifted free module over the parameter polynomials.
Only the additive and parameter-action parts of the equivalence are
needed, so no choice of an algebra tower is built into the interface. -/
structure Parameters (K B : Type) [Field K] (r : ι → R) (H : ℤ → R → Prop) (J : Finset ι) where
  coord : R ≃+ (B → Poly ↥J K)
  weight : B → ℕ
  bound (b) : weight b ≤ J.card
  times (i : ↥J) (x : R) (b : B) : coord (r i * x) b = X i * coord x b
  graded {q x} : H q x → ∀ b a, (coord x b).coeff a ≠ 0 →
    2 * ((Finsupp.degree a : ℕ) : ℤ) + weight b = q

namespace Parameters
variable {r : ι → R} {H : ℤ → R → Prop} {J : Finset ι}
  (A : Parameters K B r H J) {p m : ℕ} {q : ℤ} {x : Terms ι R}

theorem times_pow (i : ↥J) (x : R) (b : B) (m : ℕ) :
    A.coord (r i ^ m * x) b = X i ^ m * A.coord x b := by
  induction m with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul]
  | succ m ih => rw [pow_succ',mul_assoc,A.times,ih,pow_succ',mul_assoc]

include A in
theorem negative {x : R} (hq : q < 0) (hx : H q x) : x = 0 := by
  apply A.coord.injective
  rw [map_zero]
  funext b
  refine MvPolynomial.ext _ _ fun a => ?_
  change (A.coord x b).coeff a = 0
  by_contra he
  have := A.graded hx b a he
  omega

include A in
theorem nontrivial [Nonempty B] : Nontrivial R := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  apply nontrivial_of_ne (A.coord.symm (fun _ => 1)) 0
  intro he
  have hh := congrArg (fun x => A.coord x b) he
  simp at hh

/-- Restrict the subset indices to the parameters. -/
abbrev incl (J : Finset ι) : ↥J ↪ ι := Function.Embedding.subtype (fun i => i ∈ J)

theorem face_subset (J : Finset ι) (t : Finset ↥J) : t.map (incl J) ⊆ J := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact j.property

def slice (x : Terms ι R) (b : B) : Terms ↥J (Poly ↥J K) :=
  fun t => A.coord (x (t.map (incl J))) b

theorem column_slice (hx : Column p x) (b : B) : Column p (A.slice x b) := by
  intro t ht
  rw [slice,hx _ (by rwa [Finset.card_map]),map_zero]
  rfl

theorem degree_slice (hx : StageDegree H m q x) (b : B) (t : Finset ↥J) (a : ↥J →₀ ℕ)
    (ha : (A.slice x b t).coeff a ≠ 0) :
    2 * ((Finsupp.degree a : ℕ) : ℤ) + A.weight b = q + 2 * ((2*m : ℕ) : ℤ) * t.card := by
  have hd := A.graded (hx (t.map (incl J))) b a ha
  rwa [Finset.card_map] at hd

variable [DecidableEq ι]

theorem face {s : Finset ι} (hs : ∀ i ∈ s, i ∈ J) :
    (s.subtype (fun i => i ∈ J)).map (incl J) = s :=
  Finset.subtype_map_of_mem hs

theorem face_inverse (J : Finset ι) (t : Finset ↥J) :
    (t.map (incl J)).subtype (fun i => i ∈ J) = t := by
  apply Finset.map_injective (incl J)
  exact face (fun _ hi => face_subset J t hi)

theorem slice_diff (m : ℕ) (x : Terms ι R) (b : B) :
    A.slice (diff (powers r m) x) b = diff (powers X m) (A.slice x b) := by
  funext s
  rw [slice,diff_apply,Finset.sum_map,map_sum,Finset.sum_apply,diff_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slice,Finset.map_erase]
  exact A.times_pow i _ b (2*m)

def assemble (f : B → Terms ↥J (Poly ↥J K)) : Terms ι R :=
  fun s => if s ⊆ J then A.coord.symm (fun b => f b (s.subtype (fun i => i ∈ J))) else 0

theorem assemble_slice (f : B → Terms ↥J (Poly ↥J K)) (b : B) : A.slice (A.assemble f) b = f b := by
  funext t
  rw [slice,assemble,ite_eq_left (face_subset J t),A.coord.apply_symm_apply,face_inverse]

theorem column_assemble {f : B → Terms ↥J (Poly ↥J K)} (hf : ∀ b, Column p (f b)) :
    Column p (A.assemble f) := by
  intro s hs
  rw [assemble]
  split
  · next h =>
      have hc : (s.subtype (fun i => i ∈ J)).card ≠ p := by
        rw [← Finset.card_map (incl J),face (fun _ hi => h hi)]
        exact hs
      have hz : (fun b => f b (s.subtype (fun i => i ∈ J))) = 0 :=
        funext fun b => hf b _ hc
      rw [hz,map_zero]
  rfl

include A in
theorem core [CharP K 2] (hq : 0 < ((p+1 : ℕ) : ℤ) + q)
    (hx : Column (p+1) x) (hd : StageDegree H m q x) (hz : diff (powers r m) x = 0) :
    ∃ y, Column p y ∧ ∀ s ⊆ J, x s = diff (powers r m) y s := by
  have entry (b : B) :
      ∃ f, Column p f ∧ A.slice x b = diff (powers X m) f := by
    have hk : A.weight b ≤ Fintype.card ↥J := by
      rw [Fintype.card_coe]
      exact A.bound b
    apply shifted_poly_exact (A.column_slice hx b) hk hq (A.degree_slice hd b)
    rw [← A.slice_diff,hz]
    funext s
    rw [slice,Pi.zero_apply,map_zero]
    rfl
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice entry
  refine ⟨A.assemble f,A.column_assemble (fun b => (hf b).1),?_⟩
  intro s hs
  have ht := face (J := J) (s := s) (fun _ hi => hs hi)
  rw [← ht]
  apply A.coord.injective
  funext b
  let t := s.subtype (fun i => i ∈ J)
  change A.slice x b t = A.slice (diff (powers r m) (A.assemble f)) b t
  rw [A.slice_diff,A.assemble_slice,(hf b).2]

end Parameters
end CharTwo.Vertex.Stage
