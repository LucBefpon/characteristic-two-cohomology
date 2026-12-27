import PhaseTwo.ManuscriptIntervalDiagram

/-! # Corollary 9.4. Keeping the affine coordinates fixed in a restriction -/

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

/-- The scheme-theoretic restriction has the same affine factor on both sides.
In particular the horizontal arrow from either model to the corresponding
variety uses only changes of coordinates and restriction to open subsets. -/
def Restricts (p : A →ₐ[K] B) (q : S →ₐ[K] T) (x : B →ₐ[K] K) (y : T →ₐ[K] K)
    (n : ℕ) : Prop :=
  Diagram p (mapAlgHom (σ := Fin n) q) x (origin y n)

theorem reindex [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K U] [Algebra.FiniteType K V]
    {ι : Type} [Fintype ι] {n : ℕ}
    {j : MvPolynomial ι S →ₐ[K] U} {k : MvPolynomial ι T →ₐ[K] V}
    (hn : Fintype.card ι = n) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hr : Function.Surjective r) (hj : BasicOpen K j) (hk : BasicOpen K k)
    (he : g.comp p = r.comp f) (hm : k.comp (mapAlgHom q) = r.comp j)
    (hf : JetAt f (v.comp r)) (hg : JetAt g v) (hx : v.comp g = x)
    (hy : v.comp k = poly y 0) : Restricts p q x y n := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let a := (renameEquiv S e).restrictScalars K
  let b := (renameEquiv T e).restrictScalars K
  have hc : b.toAlgHom.comp (mapAlgHom q) = (mapAlgHom q).comp a.toAlgHom := by
    apply poly_ext
    · intro z
      change renameEquiv T e (mapAlgHom q (C z)) = mapAlgHom q (renameEquiv S e (C z))
      rw [mapAlgHom_apply,map_C,renameEquiv_apply,rename_C,renameEquiv_apply,rename_C,
        mapAlgHom_apply,map_C]
    intro i
    change renameEquiv T e (mapAlgHom q (X i)) = mapAlgHom q (renameEquiv S e (X i))
    rw [mapAlgHom_apply,map_X,renameEquiv_apply,rename_X,renameEquiv_apply,rename_X,
      mapAlgHom_apply,map_X]
  refine diagram hp (map_surjective q.toRingHom hq) hr (.comp hj (.equiv a)) (.comp hk (.equiv b))
    he ?_ hf hg hx ?_
  · rw [AlgHom.comp_assoc,hc,← AlgHom.comp_assoc,hm,AlgHom.comp_assoc]
  rw [← AlgHom.comp_assoc,hy]
  apply poly_ext
  · intro z
    change poly y (0 : ι → K) (renameEquiv T e (C z)) = origin y n (C z)
    rw [renameEquiv_apply,rename_C,poly_C,origin_C]
  intro i
  change poly y (0 : ι → K) (renameEquiv T e (X i)) = origin y n (X i)
  rw [renameEquiv_apply,rename_X,poly_X,origin_X,Pi.zero_apply]

theorem identity [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [CharP K 2] [IsAlgClosed K] (hp : Function.Surjective p) (x : B →ₐ[K] K) :
    Restricts p p x x 0 := by
  let a := (isEmptyAlgEquiv A (Fin 0)).restrictScalars K
  let b := (isEmptyAlgEquiv B (Fin 0)).restrictScalars K
  refine diagram hp (map_surjective p.toRingHom hp) hp (.equiv a) (.equiv b)
    (f := AlgHom.id K A) (g := AlgHom.id K B) (v := x) rfl ?_
    (JetAt.of_equiv (AlgEquiv.refl) _) (JetAt.of_equiv (AlgEquiv.refl) _) rfl
    (origin_zero x)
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
