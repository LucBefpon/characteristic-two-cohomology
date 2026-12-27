import PhaseTwo.ManuscriptSpringerCells

/-!
# Finite translated cells and images of simple-root walls
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

theorem translates [IsAlgClosed K] [Algebra.FiniteType K A]
    {a : A} (ha : (1 : G.Point K).eval a ≠ 0) :
    ∃ (s : Finset A) (d : s → G.Point K), ∀ y : G.Point K,
      ∃ i, ((d i)⁻¹*y).eval a ≠ 0 := by
  let v (g : G.Point K) := G.regularL g a
  have he (g y : G.Point K) : y.eval (v g) = (g⁻¹*y).eval a := G.regular_left a g y
  have ht : Ideal.span (Set.range v) = ⊤ := by
    by_contra hn
    obtain ⟨M,hm,hM⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨q,hq⟩ := Vertex.maximal_character K M
    let y : G.Point K := ⟨q⟩
    have hz : y.eval (v y) = 0 := hq.ge (hM (Ideal.subset_span (Set.mem_range_self y)))
    rw [he,inv_mul_cancel] at hz
    exact ha hz
  obtain ⟨s,hs,hspan⟩ := (Ideal.span_eq_top_iff_finite _).mp ht
  choose d hd using fun i : s => hs i.property
  refine ⟨s,d,fun y => ?_⟩
  by_contra! hn
  have h : Ideal.span (↑s : Set A) ≤ RingHom.ker y.eval := by
    apply Ideal.span_le.mpr
    intro t ht
    let i : s := ⟨t,ht⟩
    change y.eval i.val = 0
    rw [← hd i,he]
    exact hn i
  exact one_ne_zero ((map_one y.eval).symm.trans
    (RingHom.mem_ker.mp (h ((Ideal.eq_top_iff_one _).mp hspan))))

theorem Cells.cover [IsAlgClosed K] [Algebra.FiniteType K A] (c : Cells p G ι) :
    ∃ (s : Finset A) (d : s → G.Point K), ∀ x : G.Point K, Power p x →
      ∃ i t, x = d i * atPoint (product c.l c.u) t * (d i)⁻¹ := by
  obtain ⟨a,ha,h⟩ := c.big
  obtain ⟨s,d,hd⟩ := translates ha
  refine ⟨s,d,fun x hx => ?_⟩
  obtain ⟨g,v,rfl⟩ := c.triangulate x hx
  obtain ⟨i,hi⟩ := hd g
  obtain ⟨t,b,hb,hg⟩ := h _ hi
  obtain ⟨w,hw⟩ := c.normal b hb v
  refine ⟨i,Sum.elim t w,?_⟩
  have he : g = d i * (atPoint c.l t * b) := by rw [← hg,mul_inv_cancel_left]
  rw [he,at_product,show (Sum.elim t w ∘ Sum.inl) = t from rfl,
    show (Sum.elim t w ∘ Sum.inr) = w from rfl,←hw]
  simp only [mul_inv_rev,mul_assoc]

theorem WallFactor.compress {l u : Patch G ι} {i : ι} (h : WallFactor l u i) :
    ∃ w : Patch G ({j // j ≠ i} ⊕ {j // j ≠ i}), ∀ t : ι ⊕ ι → K,
      t (.inr i) = 0 → ∃ v, atPoint (product l u) t = atPoint w v := by
  obtain ⟨d,hd⟩ := h
  refine ⟨product d (wall u i),fun t ht => ?_⟩
  obtain ⟨a,g,he,hh⟩ := hd (t ∘ Sum.inl)
  obtain ⟨b,hb,hg⟩ := hh (t ∘ Sum.inr) ht
  obtain ⟨z,hz⟩ := wall_hit u i b hb
  refine ⟨Sum.elim a z,?_⟩
  rw [at_product,at_product,he,show (Sum.elim a z ∘ Sum.inl) = a from rfl,
    show (Sum.elim a z ∘ Sum.inr) = z from rfl,hz,←hg]
  simp only [mul_inv_rev,mul_assoc]

end
end PhaseTwo.ManuscriptSpringer
