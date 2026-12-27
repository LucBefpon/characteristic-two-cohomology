import CharTwo.TorusCup

/-!
# Inversion Tate classes on a split torus

Laurent expansion pairs every nonconstant monomial with a distinct
inverse. For an invariant, each such pair is an additive transfer.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice CharTwo.Symbol
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
  (full : Function.Surjective T.τ) (sep : G.separating)
include full sep

theorem symmetric_support (x : A) :
    ∃ (S : Finset (Lattice r)) (c : Lattice r → K), 0 ∈ S ∧
      (∀ a ∈ S, -a ∈ S) ∧ x = ∑ i ∈ S, c i • T.monomial i := by
  classical
  obtain ⟨S,c,h⟩ := T.monomials_span full sep x
  let U := insert 0 (S ∪ S.image (-·))
  refine ⟨U,fun i => if i ∈ S then c i else 0,Finset.mem_insert_self ..,?_,?_⟩
  · intro a ha
    simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ha ⊢
    rcases ha with rfl | ha | ⟨b,hb,rfl⟩
    · exact Or.inl neg_zero
    · exact Or.inr (Or.inr ⟨a,ha,rfl⟩)
    · exact Or.inr (Or.inl (by simpa using hb))
  · have hs : S ⊆ U := fun i hi => Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)
    rw [h, ← Finset.sum_subset hs (f := fun i => (if i ∈ S then c i else 0) • T.monomial i)
      (fun i _ hi => by rw [ite_eq_right hi,zero_smul])]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]

theorem inverse_sum {S : Finset (Lattice r)} (hs : ∀ a ∈ S, -a ∈ S) (c : Lattice r → K) :
    G.σ (∑ i ∈ S, c i • T.monomial i) = ∑ i ∈ S, c (-i) • T.monomial i := by
  rw [map_sum]
  refine Finset.sum_bij (fun i _ => -i) hs (fun _ _ _ _ h => neg_injective h)
    (fun i hi => ⟨-i,hs _ hi,neg_neg _⟩) ?_
  intro i _
  rw [map_smul, T.monomial_inverse full sep, neg_neg]

variable [Infinite K]

theorem fixed_transfer (x : A) (hx : G.σ x = x) :
    ∃ (c : K) (b : A), b + G.σ b = x - algebraMap K A c := by
  classical
  obtain ⟨S,c,h0,hs,rfl⟩ := T.symmetric_support full sep x
  rw [T.inverse_sum full sep hs] at hx
  have hc : ∀ i ∈ S, c (-i) = c i := by
    apply coefficient_eq (K := K) S (fun i => c (-i)) c
    intro t
    have h := congrArg (T.τ t).eval hx
    simp only [map_sum, map_smul, eval_monomial, smul_eq_mul] at h
    simpa only [smul_eq_mul, mul_comm] using h
  let b := fun i => if WellOrderingRel i (-i) then c i else 0
  have he : ∀ a ∈ S.erase 0, -a ∈ S.erase 0 := fun a ha => by
    obtain ⟨h,h'⟩ := Finset.mem_erase.mp ha
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr h,hs _ h'⟩
  refine ⟨c 0,∑ i ∈ S.erase 0, b i • T.monomial i, ?_⟩
  rw [T.inverse_sum full sep he, ← Finset.sum_add_distrib,
    ← Finset.sum_erase_add S (fun i => c i • T.monomial i) h0, T.monomial_zero full sep,
    Algebra.smul_def, mul_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
  simp only [b, neg_neg, hc i hi]
  rcases trichotomous (r := WellOrderingRel) i (-i) with hl | heq | hr
  · rw [ite_eq_left hl, ite_eq_right (asymm hl), zero_smul, add_zero]
  · exact (hne (neg_eq_self.mp heq.symm)).elim
  · rw [ite_eq_right (asymm hr), ite_eq_left hr, zero_smul, zero_add]

variable [CharP K 2]

theorem fixed_counit (x : A) (hx : G.σ x = x) :
    ∃ b, b + G.σ b = x - algebraMap K A (G.ε x) := by
  obtain ⟨c,b,h⟩ := T.fixed_transfer full sep x hx
  have h' := congrArg G.ε h
  rw [map_add, counit_inv, CharTwo.add_self_eq_zero, map_sub, AlgHom.commutes] at h'
  have hc : G.ε x = c := sub_eq_zero.mp h'.symm
  exact ⟨b, by rw [hc]; exact h⟩

theorem tate_class (z : Frontier.Tate.fixedRing G.σ.toRingHom) :
    cls G.σ.toRingHom z = algebraMap K G.T (G.ε z.val) := by
  rw [tate_algebraMap]
  exact (cls_eq_iff _ _).mpr (T.fixed_counit full sep _ z.property)

theorem tate_scalar : Function.Surjective (algebraMap K G.T) := by
  intro x
  obtain ⟨z,rfl⟩ := cls_surjective _ x
  exact ⟨_,(T.tate_class full sep z).symm⟩

theorem positive_filtration {n : ℕ} (hn : n ≠ 0) : G.F n = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨z,hz,rfl⟩ := mem_F.mp hx
  have hv : G.ε z.val = 0 := Ideal.pow_le_self hn hz
  exact (T.tate_class full sep z).trans (by rw [hv,map_zero])

end
end CharTwo.AffineGroup.Torus
