import PhaseTwo.HeightBigradedDegree
import PhaseTwo.HeightBigradedExtract

/-! # Every geometric height comparison detects the cascade degree -/

namespace PhaseTwo.HeightBigraded
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi _root_.PhaseTwo.HeightImage
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}


variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    {u : P.Data} (redG : G.Reductive)
    {R : Type} [CommRing R] [Algebra K R] {X : G.AlgebraAction R}
    {φ : Untwist K G.FirstExt ≃ₐ[K] R}

/-- The image of the highest line under an algebra equivalence is nonzero. -/
theorem line (j : u.Λ) (φ : Untwist K G.FirstExt ≃ₐ[K] R) :
    NonzeroAt (G.extUntwist redG.smooth) j φ.toAlgHom := by
  obtain ⟨a⟩ := ((u.schemeWeights_iff redG (G.extUntwist redG.smooth)).mp
    (u.ext_weights redG)).upper
  have hh := a.monomial_highest j 1
  have hn := a.monomial_ne j one_ne_zero
  have hx := HeightKernel.highest_homogeneous redG u hh (Int.toNat_of_nonneg (u.degree_nonneg j)).symm
  exact ⟨⟨_,(u.ext_highest_labels redG hx hn hh).2.2.1⟩,hh.1,
    fun hz => hn (φ.injective (hz.trans (map_zero _).symm))⟩

theorem compare (r : RationalIso (G.extUntwist redG.smooth) X φ)
    (E : u.HeightIso X) (j : u.Λ) (z : u.GrW (G.extUntwist redG.smooth)) :
    (E.equiv (r.heights u z)).val.coeff j = 0 ↔
      ((u.extRows redG).equiv z).val.coeff j = 0 := by
  have ho : X.Over (G.extUntwist redG.smooth) (Hom.id G) φ.toAlgHom := r.forward
  obtain ⟨c,hc,h⟩ := diagonal redG redG (id_matches P) ho (u.extRows redG) E (r.preservesW u)
    (i := j) (j := j) rfl rfl (line redG j φ)
  have he (g : G.Point K) : (E.equiv (r.heights u z)).val.coeff j g =
      c * ((u.extRows redG).equiv z).val.coeff j g := h z g
  constructor
  · intro hz
    funext g
    exact (mul_eq_zero.mp ((he g).symm.trans (congrFun hz g))).resolve_left hc
  intro hz
  funext g
  rw [he,hz,Pi.zero_apply,mul_zero]

theorem compare_degree (r : RationalIso (G.extUntwist redG.smooth) X φ)
    (E : u.HeightIso X) (q : ℕ) {N : Submodule K R}
    (hn : ∀ x, φ x ∈ N ↔ x ∈ G.uDegree q) (z : u.GrW X) :
    E.equiv z ∈ u.cartanPiece u.degree q ↔ u.inducedPiece X N z := by
  obtain ⟨y,rfl⟩ := (r.heights u).surjective z
  rw [r.heights_piece u hn,← u.extRows_degree redG q]
  exact ⟨fun h j hj => (compare redG r E j y).mp (h j hj),
    fun h j hj => (compare redG r E j y).mpr (h j hj)⟩

open ABReview

theorem degree_Ext (E : u.HeightIso (G.extUntwist redG.smooth)) (q : ℕ)
    (z : u.GrW (G.extUntwist redG.smooth)) :
    E.equiv z ∈ u.cartanPiece u.degree q ↔
      u.inducedPiece (G.extUntwist redG.smooth) (Untwist.sub (G.FirstExtq q)) z := by
  let r : RationalIso (G.extUntwist redG.smooth) (G.extUntwist redG.smooth)
      (AlgEquiv.refl : Untwist K G.FirstExt ≃ₐ[K] Untwist K G.FirstExt) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  exact compare_degree redG r E q (fun _ => Iff.rfl) z

theorem degree_T (E : u.HeightIso (G.tateUntwist redG.smooth)) (q : ℕ)
    (z : u.GrW (G.tateUntwist redG.smooth)) :
    E.equiv z ∈ u.cartanPiece u.degree q ↔
      u.inducedPiece (G.tateUntwist redG.smooth) (Untwist.sub (tatePiece redG q)) z := by
  have r : RationalIso (G.extUntwist redG.smooth) (G.tateUntwist redG.smooth)
      (Untwist.equiv (splitting redG)) :=
    (splitting_spec redG).equivariant.untwist redG.smooth _ _
  refine compare_degree redG r E q ?_ z
  intro x
  change splitting redG x.val ∈ tatePiece redG q ↔ x.val ∈ G.FirstExtq q
  refine ⟨?_,fun hx => ⟨x.val,hx,rfl⟩⟩
  rintro ⟨y,hy,h⟩
  exact (splitting redG).injective h ▸ hy

theorem degree_H (E : u.HeightIso (G.cupUntwist redG.smooth)) (q : ℕ)
    (z : u.GrW (G.cupUntwist redG.smooth)) :
    E.equiv z ∈ u.cartanPiece u.degree q ↔
      u.inducedPiece (G.cupUntwist redG.smooth) (Untwist.sub (G.Hq q)) z := by
  refine compare_degree redG (G.untwistBar redG.smooth) E q ?_ z
  intro x
  change G.barExt.symm x.val ∈ G.Hq q ↔ x.val ∈ G.FirstExtq q
  rw [← G.barExt_mem_iff q,AlgEquiv.apply_symm_apply]

end
end PhaseTwo.HeightBigraded
