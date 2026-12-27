import CharTwo.SymbolOrbitRanksMaps

/-! # Ranks of rectangular matrices after coefficient extension -/

noncomputable section
namespace CharTwo.OrbitLattice
open Matrix
set_option autoImplicit false
variable {m n : Type} [Fintype m] [Fintype n] {E L : Type} [Field E] [Field L]

/-- A rank factorization together with a retraction to the identity of
that size. Both equations persist under scalar extension. -/
theorem factor (M : Matrix m n E) :
    (∃ (A : Matrix m (Fin M.rank) E) (B : Matrix (Fin M.rank) n E), M = A * B) ∧
    (∃ (C : Matrix (Fin M.rank) m E) (D : Matrix n (Fin M.rank) E), C * M * D = 1) := by
  classical
  let U := LinearMap.range M.mulVecLin
  let e : U ≃ₗ[E] Fin M.rank → E := (Module.finBasis E U).equivFun
  let a := U.subtype.comp e.symm.toLinearMap
  let b := e.toLinearMap.comp M.mulVecLin.rangeRestrict
  have ha : Function.Injective a := U.subtype_injective.comp e.symm.injective
  have hb : Function.Surjective b := by
    intro y
    obtain ⟨⟨_,x,rfl⟩,hy⟩ := e.surjective y
    exact ⟨x,hy⟩
  have hab : a.comp b = M.toLin' := by
    apply LinearMap.ext
    intro x
    funext i
    change (e.symm (e (M.mulVecLin.rangeRestrict x))).val i = _
    rw [e.symm_apply_apply]
    rfl
  obtain ⟨c,hc⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  obtain ⟨d,hd⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
  have hm : M = LinearMap.toMatrix' a * LinearMap.toMatrix' b := by
    rw [← LinearMap.toMatrix'_comp,hab,LinearMap.toMatrix'_toLin']
  refine ⟨⟨_,_,hm⟩,⟨LinearMap.toMatrix' c,LinearMap.toMatrix' d,?_⟩⟩
  have hi : LinearMap.toMatrix' c * LinearMap.toMatrix' a = 1 := by
    rw [← LinearMap.toMatrix'_comp,hc,LinearMap.toMatrix'_id]
  have hj : LinearMap.toMatrix' b * LinearMap.toMatrix' d = 1 := by
    rw [← LinearMap.toMatrix'_comp,hd,LinearMap.toMatrix'_id]
  calc
    _ = LinearMap.toMatrix' c * (LinearMap.toMatrix' a * LinearMap.toMatrix' b) *
        LinearMap.toMatrix' d := congrArg (fun z => LinearMap.toMatrix' c * z * LinearMap.toMatrix' d) hm
    _ = 1 := by rw [← Matrix.mul_assoc,hi,Matrix.one_mul,hj]

theorem rank_field (M : Matrix m n E) (f : E →+* L) : (M.map f).rank = M.rank := by
  obtain ⟨⟨A,B,hab⟩,⟨C,D,hcd⟩⟩ := factor M
  have he : M.map f = A.map f * B.map f := (congrArg (fun z => z.map f) hab).trans Matrix.map_mul
  have hi : C.map f * M.map f * D.map f = 1 := by
    rw [← Matrix.map_mul,← Matrix.map_mul,hcd,Matrix.map_one f (map_zero f) (map_one f)]
  apply le_antisymm
  · calc
      _ = (A.map f * B.map f).rank := congrArg Matrix.rank he
      _ ≤ (A.map f).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin M.rank) := Matrix.rank_le_card_width _
      _ = M.rank := Fintype.card_fin _
  calc
    _ = Fintype.card (Fin M.rank) := (Fintype.card_fin _).symm
    _ = (1 : Matrix (Fin M.rank) (Fin M.rank) L).rank := Matrix.rank_one.symm
    _ = (C.map f * M.map f * D.map f).rank := congrArg Matrix.rank hi.symm
    _ ≤ (C.map f * M.map f).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (M.map f).rank := Matrix.rank_mul_le_right _ _

theorem rank_mod_two (M : Matrix m n ℤ) (L : Type) [Field L] [CharP L 2] :
    (M.map (Int.castRingHom L)).rank = (M.map (Int.castRingHom (ZMod 2))).rank := by
  let f : ZMod 2 →+* L := ZMod.castHom (dvd_refl 2) L
  have he : M.map (Int.castRingHom L) = (M.map (Int.castRingHom (ZMod 2))).map f := by
    ext i j
    exact (map_intCast f (M i j)).symm
  rw [he,rank_field]

end CharTwo.OrbitLattice
