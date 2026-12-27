import CharTwo.VertexSlices

/-!
# A finite test for spanning all weighted words

Fix homogeneous candidates for the module generators. It suffices to
span the unit and each product of such a generator with one of finitely
many algebra generators. Multiplication by a parameter automatically
preserves the space spanned by the candidate words.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer

open Regular Free
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop} {r : σ → R} {g : B → R} {w : B → ℕ}

abbrev words (K : Type) [Field K] [Algebra K R] (r : σ → R) (g : B → R) :=
  Submodule.span K (Set.range (word r g))

theorem parameter_mem (i : σ) {x : R} (hx : x ∈ words K r g) : r i * x ∈ words K r g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨b,a⟩,rfl⟩ := hy
    rw [← word_succ]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [mul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add];exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [mul_smul_comm];exact Submodule.smul_mem _ c hx

theorem times_generator {z : R} (hz : ∀ b, z * g b ∈ words K r g)
    {x : R} (hx : x ∈ words K r g) : z*x ∈ words K r g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨b,a⟩,rfl⟩ := hy
    induction a using Finsupp.induction with
    | zero => rw [word_zero];exact hz _
    | single_add i n a _ _ ih =>
      clear * - r g K z b a i n ih
      induction n with
      | zero => simpa using ih
      | succ n h =>
        rw [add_comm n 1,Finsupp.single_add,add_assoc,word_succ,mul_left_comm]
        exact parameter_mem i h
  | zero => rw [mul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add];exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [mul_smul_comm];exact Submodule.smul_mem _ c hx

theorem span_of_generators {S : Set R} (hS : Algebra.adjoin K S = ⊤)
    (h1 : (1 : R) ∈ words K r g)
    (hg : ∀ z ∈ S, ∀ b, z * g b ∈ words K r g) : words K r g = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx : x ∈ Algebra.adjoin K S := by rw [hS];trivial
  suffices h : ∀ y ∈ words K r g, x * y ∈ words K r g by
    simpa only [mul_one] using h 1 h1
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact fun _ hy => times_generator (hg z hz) hy
  | algebraMap c =>
    intro y hy
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c hy
  | add _ _ _ _ hx hy =>
    intro z hz
    rw [add_mul]
    exact Submodule.add_mem _ (hx z hz) (hy z hz)
  | mul _ _ _ _ hx hy =>
    intro z hz
    rw [mul_assoc]
    exact hx _ (hy z hz)

variable [Fintype B] [Algebra.FiniteType K R]

/-- The bound depends on the generator shifts and a finite generating
set of the target ring. It is uniform in the candidates themselves. -/
theorem spanning_test (G : Grading (algebraMap K R) H) (w : B → ℕ) :
    ∃ N : ℕ, ∀ (r : σ → R) (g : B → R), (∀ b, H (w b) (g b)) →
      (∀ {q : ℤ} {x : R}, H q x → q ≤ N → x ∈ words K r g) → words K r g = ⊤ := by
  classical
  obtain ⟨S,hS⟩ := (Algebra.FiniteType.out (R := K) (A := R))
  choose T hT using G.decompose
  let m (x : R) := (T x).sup Int.toNat
  let N := S.sup m + Finset.univ.sup w
  refine ⟨N,?_⟩
  intro r g hg hs
  apply span_of_generators hS
  · apply hs (q := 0) _ (by omega)
    simpa only [map_one] using G.scalar 1
  intro z hz b
  rw [← hT z,Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => hs (G.multiply (G.homogeneous i z) (hg b)) ?_
  have hi' : i.toNat ≤ m z := Finset.le_sup (f := Int.toNat) hi
  have hz' : m z ≤ S.sup m := Finset.le_sup (f := m) hz
  have hb : w b ≤ Finset.univ.sup w := Finset.le_sup (f := w) (Finset.mem_univ b)
  unfold N
  omega

end CharTwo.Vertex.Transfer
