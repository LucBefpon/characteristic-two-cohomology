import PhaseTwo.ManuscriptIntervalSquare

/-! # Corollary 9.4. Combining polynomial squares without changing the coefficient quotient -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open CharTwo CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.Chart
open PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {K A B S T U V : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {r : U →ₐ[K] V}
    {f : A →ₐ[K] U} {g : B →ₐ[K] V} {j : S →ₐ[K] U} {k : T →ₐ[K] V}
    {x : B →ₐ[K] K} {y : T →ₐ[K] K} {v : V →ₐ[K] K}

open MvPolynomial
variable {m n : ℕ}


theorem split_square (q : S →ₐ[K] T) (y : T →ₐ[K] K) (m n : ℕ) :
    Square (mapAlgHom (mapAlgHom q)) (mapAlgHom q) (origin (origin y n) m)
      (originAt y (Fin m) n) := by
  let a := (sumAlgEquiv S (Fin m) (Fin n)).restrictScalars K
  let b := (sumAlgEquiv T (Fin m) (Fin n)).restrictScalars K
  refine .inverse a b ?_ (split_origin y m n)
  apply poly_ext
  · intro z
    change sumAlgEquiv T (Fin m) (Fin n) (mapAlgHom q (C z)) =
      mapAlgHom (mapAlgHom q) (sumAlgEquiv S (Fin m) (Fin n) (C z))
    rw [mapAlgHom_apply,map_C]
    change sumAlgEquiv T (Fin m) (Fin n) (algebraMap T _ (q z)) =
      mapAlgHom (mapAlgHom q) (sumAlgEquiv S (Fin m) (Fin n) (algebraMap S _ z))
    rw [AlgEquiv.commutes,AlgEquiv.commutes]
    change C (C (q z)) = mapAlgHom (mapAlgHom q) (C (C z))
    rw [mapAlgHom_apply,map_C]
    change C (C (q z)) = C (mapAlgHom q (C z))
    rw [mapAlgHom_apply,map_C]
    rfl
  intro z
  change sumAlgEquiv T (Fin m) (Fin n) (mapAlgHom q (X z)) =
    mapAlgHom (mapAlgHom q) (sumAlgEquiv S (Fin m) (Fin n) (X z))
  rw [mapAlgHom_apply,map_X]
  cases z with
  | inl i => rw [sumAlgEquiv_X_inl,sumAlgEquiv_X_inl,mapAlgHom_apply,map_X]
  | inr i =>
    rw [sumAlgEquiv_X_inr,sumAlgEquiv_X_inr,mapAlgHom_apply,map_C]
    change C (X i) = C (mapAlgHom q (X i))
    rw [mapAlgHom_apply,map_X]

theorem collect_square (q : S →ₐ[K] T) (y : T →ₐ[K] K) (m n : ℕ) :
    Square (mapAlgHom q) (mapAlgHom q) (originAt y (Fin m) n) (origin y (m+n)) := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Fin m ⊕ Fin n) = m+n by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])
  refine .equiv ((renameEquiv S e).restrictScalars K) ((renameEquiv T e).restrictScalars K) ?_ ?_
  · apply poly_ext
    · intro z
      change renameEquiv T e (mapAlgHom q (C z)) = mapAlgHom q (renameEquiv S e (C z))
      rw [mapAlgHom_apply,map_C,renameEquiv_apply,rename_C,renameEquiv_apply,rename_C,
        mapAlgHom_apply,map_C]
    intro i
    change renameEquiv T e (mapAlgHom q (X i)) = mapAlgHom q (renameEquiv S e (X i))
    rw [mapAlgHom_apply,map_X,renameEquiv_apply,rename_X,renameEquiv_apply,rename_X,
      mapAlgHom_apply,map_X]
  apply poly_ext
  · intro z
    change origin y (m+n) (renameEquiv T e (C z)) = poly y (0 : Fin m ⊕ Fin n → K) (C z)
    rw [renameEquiv_apply,rename_C,origin_C,poly_C]
  intro i
  change origin y (m+n) (renameEquiv T e (X i)) = poly y (0 : Fin m ⊕ Fin n → K) (X i)
  rw [renameEquiv_apply,rename_X,origin_X,poly_X,Pi.zero_apply]

theorem PolynomialSquare.products (h : PolynomialSquare p q x y m)
    (h' : PolynomialSquare q r y v n) : PolynomialSquare p r x v (m+n) :=
  ((Square.trans h (Square.affine h' m)).trans (split_square r v m n)).trans
    (collect_square r v m n)

theorem PolynomialSquare.zero (p : A →ₐ[K] B) (x : B →ₐ[K] K) : PolynomialSquare p p x x 0 := by
  refine Square.inverse ((isEmptyAlgEquiv A (Fin 0)).restrictScalars K)
    ((isEmptyAlgEquiv B (Fin 0)).restrictScalars K) ?_ (origin_zero x)
  apply poly_ext
  · intro z
    rw [AlgHom.comp_apply,mapAlgHom_apply,map_C]
    change isEmptyAlgEquiv B (Fin 0) (algebraMap B _ (p z)) =
      p (isEmptyAlgEquiv A (Fin 0) (algebraMap A _ z))
    rw [AlgEquiv.commutes,AlgEquiv.commutes]
    rfl
  exact fun i => Fin.elim0 i

end
end PhaseTwo.ManuscriptInterval
