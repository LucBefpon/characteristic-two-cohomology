import PhaseTwo.ManuscriptPicardConormalRank

/-! # Local equations in a smooth affine group -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace Depth

open CharTwo CharTwo.AffineGroup.OrbitRank PhaseTwo.Rep
variable {K R A V : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {n r : ℕ}

theorem Conormal.mono {M I : Ideal R} (h : Conormal M I n) (hn : n ≤ r) : Conormal M I r := by
  rw [←Nat.add_sub_of_le hn]
  let f : Fin (r-n) → R := fun _ => 0
  have hb : Conormal M ⊥ (r-n) := ⟨f,fun _ => Ideal.zero_mem _,bot_le⟩
  simpa only [sup_bot_eq] using h.sup hb

theorem conormal_of_image (M I : Ideal R) {d : R →ₗ[K] R ⧸ (M*I)}
    (hi : ∀ a ∈ I, d a = Ideal.Quotient.mkₐ K (M*I) a)
    (hs : ∀ u ∈ d.range, ∃ a ∈ I, d a = u) [Module.Finite K d.range] :
    Conormal M I (Module.finrank K d.range) := by
  let b := Module.finBasis K d.range
  choose f hf he using fun i => hs _ (b i).property
  refine ⟨f,hf,?_⟩
  intro a ha
  let v := d.rangeRestrict a
  let z := ∑ i, b.repr v i • f i
  have hz : z ∈ Ideal.span (Set.range f) := by
    apply Ideal.sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  have hz' : z ∈ I := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf i) hz
  have hv : d z = d a := by
    change d z = v.val
    have h := congrArg (fun w : d.range => w.val) (b.sum_repr v)
    simpa only [z,map_sum,map_smul,he,Submodule.coe_sum,SetLike.val_smul] using h
  have hm : a-z ∈ M*I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ K (M*I) (a-z) = 0
    rw [map_sub,←hi _ ha,←hi _ hz',hv,sub_self]
  exact Submodule.mem_sup.mpr ⟨z,hz,_,hm,add_sub_cancel _ _⟩

theorem tangent_bound {q : Poly (Fin n) K →ₐ[K] A} (hq : Function.Surjective q)
    (hs : InfSmooth K A) (x : A →ₐ[K] K) :
    Module.finrank K (tangentSpace x) ≤ n ∧
      Conormal (RingHom.ker (x.comp q)) (RingHom.ker q) (n - Module.finrank K (tangentSpace x)) := by
  obtain ⟨d,hd,hi,hu⟩ := split_conormal hq hs x
  let := hd.finite
  have ht := hd.dim hq hu
  exact ⟨le_trans (Nat.le_add_left _ _) ht,(conormal_of_image _ _ hi hu).mono
    (Nat.le_sub_iff_add_le (le_trans (Nat.le_add_left _ _) ht) |>.mpr ht)⟩

theorem factor_point {q : R →ₐ[K] A} (hq : Function.Surjective q) (y : R →ₐ[K] K)
    (hy : RingHom.ker q ≤ RingHom.ker y) : ∃ x : A →ₐ[K] K, x.comp q = y := by
  let u := Ideal.quotientKerAlgEquivOfSurjective hq
  let w := Ideal.Quotient.liftₐ (RingHom.ker q) y (fun _ ha => hy ha)
  refine ⟨w.comp u.symm.toAlgHom,?_⟩
  apply AlgHom.ext
  intro a
  change w (u.symm (u (Ideal.Quotient.mk _ a))) = _
  rw [u.symm_apply_apply]
  rfl

theorem group_equations [IsAlgClosed K] {q : Poly (Fin n) K →ₐ[K] A} (hq : Function.Surjective q)
    (G : AffineGroup K A) (hs : InfSmooth K A) :
    Module.finrank K G.lie ≤ n ∧ LocalGenerators (RingHom.ker q) (n - Module.finrank K G.lie) := by
  constructor
  · rw [(tangentTranslate (1 : G.Point K)).finrank_eq]
    exact (tangent_bound hq hs _).1
  intro M hM hm
  obtain ⟨y,rfl⟩ := Vertex.maximal_character K M
  obtain ⟨x,rfl⟩ := factor_point hq y hm
  rw [(tangentTranslate (⟨x⟩ : G.Point K)).finrank_eq]
  exact (tangent_bound hq hs x).2

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
