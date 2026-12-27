import CharTwo.VertexGeneration

/-!
# Weighted presentations from regular parameter quotients

For degree d parameters the critical last residue degree is
(d−1) times the number of parameters. Regularity proves independence
of the lifted monomials, while the positive grading proves spanning.
-/

noncomputable section
namespace CharTwo.Vertex.Free

open Regular Transfer MvPolynomial
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    [Fintype σ] [Fintype B]

/-- One nonzero monomial coefficient in a family of polynomials. -/
def entry [DecidableEq B] (k : Key σ B) (c : K) (j : B) : Poly σ K :=
  if j = k.1 then monomial k.2 c else 0

omit [Fintype σ] in
theorem combine_entry [DecidableEq B] (r : σ → R) (g : B → R) (k : Key σ B) (c : K) :
    combine (algebraMap K R) r g (entry k c) = c • word r g k := by
  change ∑ b, aeval r (entry k c b) * g b = _
  rw [Finset.sum_eq_single k.1]
  · rw [entry,ite_eq_left rfl,word_smul]
  · intro b _ hb
    rw [entry,ite_eq_right hb,map_zero,zero_mul]
  exact fun h => (h (Finset.mem_univ _)).elim

omit [Fintype σ] [Fintype B] in
theorem coeff_entry [DecidableEq B] [DecidableEq σ] (i k : Key σ B) (c : K) :
    (entry k c i.1).coeff i.2 = if i = k then c else 0 := by
  classical
  by_cases hi : i = k
  · subst k
    rw [entry,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right hi,entry]
  split
  · next he => rw [coeff_monomial,ite_eq_right (fun h => hi (Prod.ext he h.symm))]
  rfl

theorem independent_of_regular [DecidableEq σ] (h : Chain r ∅)
    (hi : Independent (algebraMap K R) r g) : LinearIndependent K (word r g) := by
  classical
  rw [linearIndependent_iff']
  intro S c hc i hiS
  have he : ∑ k ∈ S, entry k (c k) = (0 : B → Poly σ K) := by
    apply h.combine_injective hi
    rw [map_sum,map_zero]
    simpa only [combine_entry] using hc
  have hv := congrArg (fun f : B → Poly σ K => (f i.1).coeff i.2) he
  change ((∑ k ∈ S, entry k (c k) : B → Poly σ K) i.1).coeff i.2 = 0 at hv
  rw [Finset.sum_apply,coeff_sum] at hv
  simpa only [coeff_entry,Finset.sum_ite_eq,ite_eq_left hiS] using hv

theorem span_of_residue (G : Grading (algebraMap K R) H) (hd : 0 < d)
    (hr : ∀ i, H d (r i)) (hg : ∀ b, H (w b) (g b))
    (hs : ∀ x, ∃ c : B → K, x - (∑ b, algebraMap K R (c b) * g b) ∈ generated r Finset.univ) :
    words K r g = ⊤ := by
  have hgen (n : ℕ) (q : ℤ) (hq : q < n) (x : R) (hx : H q x) : x ∈ words K r g := by
    induction n generalizing q x with
    | zero =>
      rw [G.positive (by omega) hx]
      exact Submodule.zero_mem _
    | succ n ih =>
      obtain ⟨c,hc⟩ := hs x
      obtain ⟨u,hu⟩ := generated_sum hc
      have he := congrArg (G.proj q) hu
      rw [map_sub,G.fixed hx,map_sum,map_sum] at he
      rw [sub_eq_iff_eq_add'.mp he]
      apply Submodule.add_mem
      · apply Submodule.sum_mem
        intro b _
        rw [← Algebra.smul_def,G.smul,G.on_pure (hg b)]
        apply Submodule.smul_mem
        split
        · rw [← word_zero r g b]
          exact Submodule.subset_span (Set.mem_range_self _)
        exact Submodule.zero_mem _
      apply Submodule.sum_mem
      intro i _
      rw [G.times (hr i)]
      exact parameter_mem _ (ih _ (by omega) _ (G.homogeneous _ _))
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨T,hT⟩ := G.decompose x
  rw [← hT]
  exact Submodule.sum_mem _ fun q _ => hgen (q.toNat+1) _ (by omega) _ (G.homogeneous q x)

variable [DecidableEq σ]

/-- A regular sequence with a sharp residue bound suffices for all the
graded and freeness conditions used in the transfer. -/
theorem presentation_of_regular (G : Grading (algebraMap K R) H) (hd : 0 < d)
    (hr : ∀ i, H d (r i)) [Module.Finite K (R ⧸ generated r Finset.univ)]
    (h : Chain r ∅)
    (ht : VanishAbove (generated r Finset.univ) H ((d-1) * Fintype.card σ)) :
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R), Presentation K H d w r g := by
  obtain ⟨B,hB,g,w,hw,hg,hi,hs⟩ := bounded_residue G ht
  refine ⟨B,hB,w,g,hd,?_,hr,hg,independent_of_regular h hi,span_of_residue G hd hr hg hs⟩
  intro b
  have he : (((d-1 : ℕ) : ℤ)) = d-1 := by omega
  rw [← he]
  exact_mod_cast hw b

end CharTwo.Vertex.Free
