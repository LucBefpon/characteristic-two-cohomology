import PhaseTwo.ManuscriptSubgroupsCommon

/-! # Corollary 10.3, geometric points of the conjugation image -/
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

/-- If all K-points over the vanishing ideal of x are in the image,
the geometric point x is itself in the image. -/
theorem transfer [IsAlgClosed K] [IsAlgClosed L] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] (f : A →ₐ[K] B) (x : A →ₐ[K] L)
    (h : ∀ z : A →ₐ[K] K, RingHom.ker x ≤ RingHom.ker z → ∃ w : B →ₐ[K] K, w.comp f = z) :
    ∃ y : B →ₐ[K] L, y.comp f = x := by
  let I := RingHom.ker x
  let J := I.map f
  let q := Ideal.Quotient.mkₐ K I
  let r := Ideal.Quotient.mkₐ K J
  let f' := Ideal.Quotient.liftₐ I (r.comp f) (fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f ha))
  let x' := Ideal.Quotient.liftₐ I x (fun _ ha => ha)
  have hx : Function.Injective x' := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    exact fun ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let : I.IsPrime := RingHom.ker_isPrime _
  have hf : Function.Injective f' := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    intro ha
    have hm : f a ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show I.radical ≤ I from (Ideal.IsPrime.radical ‹I.IsPrime›).le)
    apply (Vertex.vanishes_iff_radical K I a).mp
    intro z hz
    obtain ⟨w,rfl⟩ := h z hz
    have hw : J ≤ RingHom.ker w := Ideal.map_le_iff_le_comap.mpr hz
    exact hw hm
  obtain ⟨y,hy⟩ := common_lift f' x' hf hx
  exact ⟨y.comp r,AlgHom.ext fun a => DFunLike.congr_fun hy (q a)⟩

end
end PhaseTwo.ManuscriptSubgroups
