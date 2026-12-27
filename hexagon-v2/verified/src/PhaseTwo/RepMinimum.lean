import PhaseTwo.RepHighest

/-!
# An extremal Bruhat cell for a conjugacy class

A double coset representative can be shifted to the left by conjugation.
Minimize the height of the corresponding regular weight. This gives a
uniform lower bound on the least weight heights of all conjugates. For
an involution the normalizer action of each Bruhat cell is involutive.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem minimum_realized (F : G.Flag) (P : G.Point K → Prop) (f : Module.End ℤ F.P → ℤ)
    (hex : ∃ n, P n ∧ ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements n w.toLinearMap) :
    ∃ n, P n ∧ ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements n w.toLinearMap ∧
      ∀ m, P m → ∀ v : F.P ≃ₗ[ℤ] F.P, F.Implements m v.toLinearMap →
        f w.toLinearMap ≤ f v.toLinearMap := by
  classical
  let := F.normalizer_finite
  let := Fintype.ofFinite F.normalizerMaps
  let Q : F.normalizerMaps → Prop := fun z =>
    ∃ n, P n ∧ ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements n w.toLinearMap ∧ w.toLinearMap = z.val
  let S := Finset.univ.filter Q
  have hs : S.Nonempty := by
    obtain ⟨n,hp,w,hn⟩ := hex
    exact ⟨⟨_,n,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,hp,w,hn,rfl⟩⟩
  obtain ⟨z,hz,hl⟩ := S.exists_min_image (fun t => f t.val) hs
  obtain ⟨n,hp,w,hn,he⟩ := (Finset.mem_filter.mp hz).2
  refine ⟨n,hp,w,hn,fun m hm v hv => ?_⟩
  rw [he]
  exact hl ⟨_,m,hv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m,hm,v,hv,rfl⟩)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem conjugate_inv {y z : G.Point K} (hy : y⁻¹ = y) (he : IsConj y z) : z⁻¹ = z := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp he
  rw [mul_inv_rev,mul_inv_rev,inv_inv,hy,mul_assoc]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem shift_cell (F : G.Flag) {y b n c : G.Point K} (h : IsConj y (b * n * c))
    (hb : b ∈ F.plus) (hc : c ∈ F.plus) : ∃ u ∈ F.plus, IsConj y (n * u) := by
  refine ⟨_,F.plus.mul_mem hc hb,h.trans (isConj_iff.mpr ⟨b⁻¹,?_⟩)⟩
  simp only [inv_inv,mul_assoc,inv_mul_cancel_left]

theorem minimum_cell (red : G.Reductive) (y : G.Point K)
    {x : A} (hx : x ≠ 0) (hh : d.weights.Highest G.regularL d.rootSum x) :
    ∃ n b : G.Point K, b ∈ F.plus ∧ IsConj y (n * b) ∧
      ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements n w.toLinearMap ∧
        ∀ z, IsConj y z → ∀ i, LowestAt d (G.regularL z x) i →
          d.height (w d.rootSum) ≤ d.height i := by
  let P : G.Point K → Prop := fun n => ∃ b ∈ F.plus, IsConj y (n * b)
  have hex : ∃ n, P n ∧ ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements n w.toLinearMap := by
    obtain ⟨b,hb,n,w,hn,c,hc,he⟩ := bruhat red F d y
    exact ⟨n,shift_cell F (he ▸ IsConj.refl y) hb hc,w,hn⟩
  obtain ⟨n,⟨b,hb,hc⟩,w,hn,hl⟩ := minimum_realized F P (fun w => d.height (w d.rootSum)) hex
  refine ⟨n,b,hb,hc,w,hn,fun z hz i hi => ?_⟩
  obtain ⟨p,hp,m,v,hm,q,hq,rfl⟩ := bruhat red F d z
  rw [hi.unique (cell_lowest red hx hh hp hm hq)]
  exact hl _ (shift_cell F hz hp hq) _ hm

theorem inverse_action (red : G.Reductive) (d : F.Data) {n b : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap) (hb : b ∈ F.plus)
    (h : (n * b)⁻¹ = n * b) : F.Implements n⁻¹ w.toLinearMap := by
  obtain ⟨x,hx,hh⟩ := exists_highest red d
  have h₁ := cell_lowest red hx hh F.plus.one_mem hn hb
  have h₂ := cell_lowest red hx hh (F.plus.inv_mem hb) hn.inv_equiv F.plus.one_mem
  rw [one_mul] at h₁
  rw [mul_one,← mul_inv_rev,h] at h₂
  have he := sum_injective red d hn.inv_equiv hn (h₂.unique h₁)
  exact he ▸ hn.inv_equiv

end PhaseTwo.Rep
