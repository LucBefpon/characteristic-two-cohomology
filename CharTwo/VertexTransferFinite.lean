import Mathlib.RingTheory.FiniteType
import CharTwo.VertexSplit

/-!
# Finite generation in the filtered ring

A finite parameter and generator list in the associated graded gives a
finite list of generators in R by lifting every pure-height component.
Subtracting the leading part of a product leaves lower heights.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Split

open Free Regular
set_option autoImplicit false

variable {σ B K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    (A : Split K HC HR) {S : Subalgebra K R} {n m j : ℕ} {x y : C}

theorem product_projection (hx : A.proj n x = x) (hy : A.proj m y = y) (i : ℕ) :
    A.proj i (x*y) = if i = n+m then x*y else 0 := by
  have ht := A.leading hx hy (n+m) le_rfl
  rw [ite_eq_left rfl] at ht
  have he := A.orthogonal i (n+m) (A.lift.symm (A.lift x * A.lift y))
  rwa [ht] at he

theorem lift_product (hx : A.proj n x = x) (hy : A.proj m y = y)
    (ha : A.lift x ∈ S) (hb : A.lift y ∈ S)
    (hlow : ∀ i < n+m, ∀ z, A.lift (A.proj i z) ∈ S) : A.lift (x*y) ∈ S := by
  let z := A.lift.symm (A.lift x * A.lift y) - x*y
  have hz : A.lift z ∈ S := by
    obtain ⟨T,hT⟩ := A.decompose z
    rw [← hT,map_sum]
    apply S.sum_mem
    intro i _
    by_cases hi : i < n+m
    · exact hlow i hi z
    have he : A.proj i z = 0 := by
      rw [show z = _ from rfl,map_sub,A.leading hx hy i (by omega),A.product_projection hx hy,sub_self]
    rw [he,map_zero]
    exact S.zero_mem
  unfold z at hz
  rw [map_sub,LinearEquiv.apply_symm_apply] at hz
  simpa only [sub_sub_cancel] using S.sub_mem (S.mul_mem ha hb) hz

theorem lift_product_component (ha : ∀ i ≤ j, A.lift (A.proj i x) ∈ S)
    (hb : ∀ i ≤ j, A.lift (A.proj i y) ∈ S)
    (hlow : ∀ i < j, ∀ z, A.lift (A.proj i z) ∈ S) : A.lift (A.proj j (x*y)) ∈ S := by
  obtain ⟨U,hU⟩ := A.decompose x
  obtain ⟨V,hV⟩ := A.decompose y
  rw [← hU,← hV,Finset.sum_mul,map_sum,map_sum]
  apply S.sum_mem
  intro n _
  rw [Finset.mul_sum,map_sum,map_sum]
  apply S.sum_mem
  intro m _
  rw [A.product_projection (A.pure n x) (A.pure m y)]
  split
  · next he =>
      subst j
      exact A.lift_product (A.pure n x) (A.pure m y) (ha n (by omega)) (hb m (by omega)) hlow
  rw [map_zero]
  exact S.zero_mem

variable [Fintype σ] [Fintype B]
    {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C}

omit [Fintype B] in
theorem generates (P : Presentation K HC d w r g)
    (hr : ∀ i n, A.lift (A.proj n (r i)) ∈ S)
    (hg : ∀ b n, A.lift (A.proj n (g b)) ∈ S) : S = ⊤ := by
  have h (n : ℕ) (x : C) : A.lift (A.proj n x) ∈ S := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      have hx : x ∈ Submodule.span K (Set.range (word r g)) := by rw [P.spanning];trivial
      suffices h : ∀ j ≤ n, A.lift (A.proj j x) ∈ S from h n le_rfl
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨⟨b,a⟩,rfl⟩ := hy
        induction a using Finsupp.induction with
        | zero => rw [word_zero];exact fun j _ => hg b j
        | single_add i m a ha hm hu =>
          clear ha hm
          induction m with
          | zero => simpa using hu
          | succ m hv =>
            intro j hj
            rw [add_comm m 1,Finsupp.single_add,add_assoc,word_succ]
            exact A.lift_product_component (fun l _ => hr i l)
              (fun l hl => hv l (hl.trans hj)) (fun l hl => ih l (hl.trans_le hj))
      | zero => intro j _;rw [map_zero,map_zero];exact S.zero_mem
      | add _ _ _ _ hu hv =>
        intro j hj
        rw [map_add,map_add]
        exact S.add_mem (hu j hj) (hv j hj)
      | smul c _ _ hu =>
        intro j hj
        rw [map_smul,map_smul]
        exact S.smul_mem (hu j hj) _
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := A.lift.surjective y
  obtain ⟨T,hT⟩ := A.decompose x
  rw [← hT,map_sum]
  exact S.sum_mem (fun i _ => h i x)

include A in
theorem finiteType (P : Presentation K HC d w r g) : Algebra.FiniteType K R := by
  classical
  let v : σ ⊕ B → C := Sum.elim r g
  let z (i : σ ⊕ B) (n : ℕ) := A.lift (A.proj n (v i))
  let T := Finset.univ.biUnion fun i => (A.decompose (v i)).choose.image (z i)
  let S := Algebra.adjoin K (T : Set R)
  have hz (i : σ ⊕ B) (n : ℕ) : z i n ∈ S := by
    by_cases hn : n ∈ (A.decompose (v i)).choose
    · exact Algebra.subset_adjoin (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩)
    unfold z
    rw [A.outside (A.decompose (v i)).choose_spec hn,map_zero]
    exact S.zero_mem
  exact ⟨T,A.generates P (fun i => hz (.inl i)) (fun b => hz (.inr b))⟩

end CharTwo.Vertex.Transfer.Split
