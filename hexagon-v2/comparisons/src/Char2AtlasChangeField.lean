import Char2AtlasUniform

/-!
Independence of the common fraction field. The comparison on sheaves
needs agreement on R alone. Neither operator needs a rational formula.
-/
namespace Char2Atlas
open TopologicalSpace
open scoped nonZeroDivisors
noncomputable section
set_option autoImplicit false

variable {K E Q R Y : Type} [Field K] [Field E] [Field Q] [CommRing R] [Algebra K R]
    [Algebra K E] [Algebra K Q] [Algebra R E] [Algebra R Q]
    [IsScalarTower K R E] [IsScalarTower K R Q]
    [TopologicalSpace Y] {L : Y → Subalgebra K E} {M : Y → Subalgebra K Q}
    {O U V : Opens Y} {e : ℕ}

namespace ChangeField

variable (f : E ≃ₐ[R] Q) (hr : ∀ y z, z ∈ L y ↔ f z ∈ M y)

/-- The K-algebra isomorphism of sections on one open. -/
def sections (U : Opens Y) : Sec L U ≃ₐ[K] Sec M U where
  toFun s := ⟨fun x => f (s.val x), (sec_locally s).map f,
    fun x => (hr _ _).mp (sec_mem s x)⟩
  invFun s := ⟨fun x => f.symm (s.val x), (sec_locally s).map f.symm,
    fun x => (hr _ _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact sec_mem s x)⟩
  left_inv s := sec_ext fun _ => f.symm_apply_apply _
  right_inv s := sec_ext fun _ => f.apply_symm_apply _
  map_add' _ _ := sec_ext fun _ => map_add f _ _
  map_mul' _ _ := sec_ext fun _ => map_mul f _ _
  commutes' k := sec_ext fun _ => (f.restrictScalars K).commutes k

theorem natural (i : V ≤ U) (s : Sec L U) :
    restrict i (sections f hr U s) = sections f hr V (restrict i s) := rfl

def pull (τ : Operator M e) : Operator L e where
  app U := (sections f hr U).symm.toAlgHom.toAddMonoidHom.comp
    ((τ.app U).comp (sections f hr U).toAlgHom.toAddMonoidHom)
  natural := by
    intro U V i s
    exact congrArg (sections f hr V).symm (τ.natural i (sections f hr U s))
  linear U a b := by
    let m := sections f hr U
    change m.symm (τ.app U (m (a ^ (2 ^ e) * b))) = a * m.symm (τ.app U (m b))
    rw [map_mul, map_pow, τ.linear, map_mul, AlgEquiv.symm_apply_apply]

theorem coords (a : RegularBase R L O) (b : RegularBase R M O) (r : R) :
    sections f hr O (baseOn a le_rfl r) = baseOn b le_rfl r :=
  sec_ext fun _ => f.commutes _

theorem intertwines [PreirreducibleSpace Y] (o : OrbitOpen R L O) (b : RegularBase R M O)
    (ho : (O : Set Y).Nonempty) (C : R →+ R) {σ : Operator L e} {τ : Operator M e}
    (hs : ∀ r, σ.app O (baseOn o.regular le_rfl r) = baseOn o.regular le_rfl (C r))
    (ht : ∀ r, τ.app O (baseOn b le_rfl r) = baseOn b le_rfl (C r))
    (U : Opens Y) (s : Sec L U) :
    sections f hr U (σ.app U s) = τ.app U (sections f hr U s) := by
  have eq : σ = pull f hr τ := by
    apply o.unique ho
    intro r
    rw [hs]
    change _ = (sections f hr O).symm
      (τ.app O (sections f hr O (baseOn o.regular le_rfl r)))
    rw [coords f hr o.regular b, ht, ← coords f hr o.regular b]
    exact ((sections f hr O).symm_apply_apply _).symm
  rw [eq]
  exact (sections f hr U).apply_symm_apply _

variable [IsFractionRing R E] [IsFractionRing R Q]

theorem base (K : Type) [Field K] [Algebra K R] [Algebra K E] [Algebra K Q]
    [IsScalarTower K R E] [IsScalarTower K R Q] (p : PrimeSpectrum R) (z : E) :
    z ∈ Base.rings K R E p ↔ f z ∈ Base.rings K R Q p := by
  rw [Base.mem_iff, Base.mem_iff]
  refine exists_congr fun b => exists_congr fun a => and_congr_right fun _ => ?_
  rw [← f.injective.eq_iff, map_mul, f.commutes, f.commutes]

def canonical (K R E Q : Type) [Field K] [CommRing R] [Field E] [Field Q] [Algebra K R]
    [Algebra K E] [Algebra K Q] [Algebra R E] [Algebra R Q]
    [IsScalarTower K R E] [IsScalarTower K R Q] [IsFractionRing R E] [IsFractionRing R Q]
    (U : Opens (PrimeSpectrum R)) :
    Sec (Base.rings K R E) U ≃ₐ[K] Sec (Base.rings K R Q) U :=
  let g := IsLocalization.algEquiv (nonZeroDivisors R) E Q
  sections g (base g K) U

theorem independent [IsDomain R] (C : R →+ R)
    {σ : Operator (Base.rings K R E) e} {τ : Operator (Base.rings K R Q) e}
    (hs : ∀ r, σ.app ⊤ (baseOn (Base.regular K R E) le_rfl r) =
      baseOn (Base.regular K R E) le_rfl (C r))
    (ht : ∀ r, τ.app ⊤ (baseOn (Base.regular K R Q) le_rfl r) =
      baseOn (Base.regular K R Q) le_rfl (C r))
    (U : Opens (PrimeSpectrum R)) (s : Sec (Base.rings K R E) U) :
    canonical K R E Q U (σ.app U s) = τ.app U (canonical K R E Q U s) := by
  let g := IsLocalization.algEquiv (nonZeroDivisors R) E Q
  exact intertwines g (base g K) Base.self.orbitOpen (Base.regular K R Q)
    ⟨⊥, trivial⟩ C hs ht U s

end ChangeField
end
end Char2Atlas
