import CharTwo.LocalSmallDegree

/-!
# A quotient coordinate of a quadratic field

Set the u and v variables to zero to obtain the candidate for the
residual quadratic field. When the value on the kernel v = 0 depends
only on z, this gives the identity on polynomial cochains needed for
the second-page computation.
-/

namespace CharTwo.Local.Pairs
noncomputable section
open MvPolynomial
variable {I J K : Type} [Field K]

def onKernel : Q (Slots I J) K →ₐ[K] Q (Slots I J) K :=
  aeval (Sum.elim (fun i => X (u i)) (Sum.elim (fun j => X (z j)) (fun _ => 0)))

theorem onKernel_u (i : I) : onKernel (J := J) (K := K) (X (u i)) = X (u i) := aeval_X _ _
theorem onKernel_z (j : J) : onKernel (I := I) (K := K) (X (z j)) = X (z j) := aeval_X _ _
theorem onKernel_v (i : I) : onKernel (J := J) (K := K) (X (v i)) = 0 := aeval_X _ _

theorem onKernel_hom {n : ℕ} {p : Q (Slots I J) K} (h : p.IsHomogeneous n) :
    (onKernel p).IsHomogeneous n := by
  refine map_homogeneous _ ?_ h
  rintro (i | j | i)
  · rw [onKernel_u]; exact isHomogeneous_X _ _
  · rw [onKernel_z]; exact isHomogeneous_X _ _
  · rw [onKernel_v]; exact isHomogeneous_zero _ _ _

theorem onKernel_restrict (p : Q (Slots I J) K) : restrict (onKernel p) = restrict p := by
  have h : (restrict (I := I) (J := J) (K := K)).comp onKernel = restrict := by
    apply MvPolynomial.algHom_ext
    rintro (i | j | i)
    · rw [AlgHom.comp_apply, onKernel_u]
    · rw [AlgHom.comp_apply, onKernel_z]
    · rw [AlgHom.comp_apply, onKernel_v, map_zero, restrict_v]
  exact DFunLike.congr_fun h p

theorem onKernel_eval (p : Q (Slots I J) K) (y : Slots I J → K) :
    aeval (R := K) y (onKernel p) = aeval (fun s => aeval (R := K) y (onKernel (X s))) p := by
  have h : (aeval (R := K) y).comp onKernel = aeval (fun s => aeval (R := K) y (onKernel (X s))) := by
    apply MvPolynomial.algHom_ext
    intro s
    rw [AlgHom.comp_apply, aeval_X]
  exact DFunLike.congr_fun h p

theorem restriction_ext {p q : Q (Slots I J) K} (hp : p.IsHomogeneous 2)
    (hq : q.IsHomogeneous 2) (h : ∀ y : Slots I J → K, (∀ i, y (v i) = 0) →
      aeval (R := K) y p = aeval (R := K) y q) : restrict p = restrict q := by
  have he : onKernel p = onKernel q := by
    apply small_degree_ext (le_refl 2) (onKernel_hom hp) (onKernel_hom hq)
    intro y
    rw [onKernel_eval, onKernel_eval]
    exact h _ fun i => by rw [onKernel_v, map_zero]
  rw [← onKernel_restrict p, ← onKernel_restrict q, he]

def onSection : Q (Slots I J) K →ₐ[K] Q J K :=
  aeval (Sum.elim (fun _ => 0) (Sum.elim X (fun _ => 0)))

theorem onSection_u (i : I) : onSection (J := J) (K := K) (X (u i)) = 0 := aeval_X _ _
theorem onSection_z (j : J) : onSection (I := I) (K := K) (X (z j)) = X j := aeval_X _ _
theorem onSection_v (i : I) : onSection (J := J) (K := K) (X (v i)) = 0 := aeval_X _ _

theorem onSection_hom {n : ℕ} {p : Q (Slots I J) K} (h : p.IsHomogeneous n) :
    (onSection p).IsHomogeneous n := by
  refine map_homogeneous _ ?_ h
  rintro (i | j | i)
  · rw [onSection_u]; exact isHomogeneous_zero _ _ _
  · rw [onSection_z]; exact isHomogeneous_X _ _
  · rw [onSection_v]; exact isHomogeneous_zero _ _ _

def pad (y : J → K) : Slots I J → K := Sum.elim (fun _ => 0) (Sum.elim y (fun _ => 0))

theorem onSection_eval (p : Q (Slots I J) K) (y : J → K) :
    aeval (R := K) y (onSection p) = aeval (pad y) p := by
  have h : (aeval (R := K) y).comp (onSection (I := I)) = aeval (pad y) := by
    apply MvPolynomial.algHom_ext
    rintro (i | j | i)
    · rw [AlgHom.comp_apply, onSection_u, map_zero, aeval_X]; rfl
    · rw [AlgHom.comp_apply, onSection_z, aeval_X, aeval_X]; rfl
    · rw [AlgHom.comp_apply, onSection_v, map_zero, aeval_X]; rfl
  exact DFunLike.congr_fun h p

theorem rename_z_eval (p : Q J K) (y : Slots I J → K) :
    aeval (R := K) y (rename z p) = aeval (fun j => y (z j)) p := by
  have h : (aeval (R := K) y).comp (rename z) = aeval (fun j => y (z j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, rename_X, aeval_X, aeval_X]
  exact DFunLike.congr_fun h p

def residual (F : Split (Slots I J) K) (j : J) : Q J K := onSection (F.d₁ (X (z j)))

theorem residual_hom (F : Split (Slots I J) K) (j : J) :
    (residual F j).IsHomogeneous 2 := onSection_hom (F.quadratic _)

theorem residual_descends (F : Split (Slots I J) K) (j : J)
    (h : ∀ y : Slots I J → K, (∀ i, y (v i) = 0) →
      aeval (R := K) y (F.d₁ (X (z j))) = aeval (fun l => y (z l)) (residual F j)) :
    restrict (F.d₁ (X (z j))) = C (residual F j) := by
  rw [← restrict_rename]
  apply restriction_ext (F.quadratic _)
  · exact map_homogeneous _ (fun l => by rw [rename_X]; exact isHomogeneous_X _ _)
      (residual_hom F j)
  · intro y hy
    rw [rename_z_eval]
    exact h y hy

end
end CharTwo.Local.Pairs
