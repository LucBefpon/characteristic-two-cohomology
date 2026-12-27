import PhaseTwo.CanonicalRationalGeometric

/-!
# Comparing actual coactions after a field extension

A tensor comparison is stronger than agreement on points. Here the
comparison follows directly by naturality with respect to the injective
maps from the canonical pieces into the two graded rings.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {D : ℕ} {p i j : ℤ} {w : Omega U D p}
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S} {V : IndexedAlgebra L S ℤ} {Y : (G.extendField L).AlgebraAction S}
    {z : Omega V D p} {Z : G.Representation (Omega U D j)}

section
variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module L N]

/-- Extend a coaction and then apply the given map to its module factor. -/
def coactChange (W : G.Representation M) (T : L ⊗[K] M →ₗ[L] N) :
    L ⊗[K] M →ₗ[L] N ⊗[L] (L ⊗[K] A) :=
  (TensorProduct.map T LinearMap.id).comp
    ((TensorProduct.AlgebraTensorModule.distribBaseChange K L M A).toLinearMap.comp
      (W.coact.baseChange L))

theorem coactChange_tmul (W : G.Representation M) (T : L ⊗[K] M →ₗ[L] N)
    (s : L) (x : M) : coactChange W T (s ⊗ₜ[K] x) =
    TensorProduct.map T LinearMap.id
      (TensorProduct.AlgebraTensorModule.distribBaseChange K L M A (s ⊗ₜ[K] W.coact x)) := by
  rw [coactChange,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.baseChange_tmul]
  rfl

theorem coactChange_eval (W : G.Representation M) (T : L ⊗[K] M →ₗ[L] N)
    (g : (G.extendField L).Point L) (x : L ⊗[K] M) :
    Bar.FiniteGroup.slice g.eval.toLinearMap (coactChange W T x) =
      T (W.onTest L (G.restrictPoint L L g) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s x =>
    rw [coactChange_tmul,Representation.onTest_tmul]
    generalize W.coact x = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,smul_add,hx,hy]
    | tmul x a =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.map_tmul,LinearMap.id_apply,Bar.FiniteGroup.slice_simple,
        Representation.specialize_tmul,TensorProduct.smul_tmul',smul_eq_mul,mul_comm,
        ← smul_eq_mul,← TensorProduct.smul_tmul',map_smul]
      rfl

theorem coactChange_iff (sep : (G.extendField L).separating) (W : G.Representation M)
    (W' : (G.extendField L).Representation N) (T : L ⊗[K] M →ₗ[L] N) :
    (∀ x, W'.coact (T x) = coactChange W T x) ↔
      ∀ (g : (G.extendField L).Point L) x,
        W'.onPoints g (T x) = T (W.onTest L (G.restrictPoint L L g) x) := by
  constructor
  · intro h g x
    rw [← coactChange_eval,← h]
    rfl
  intro h x
  apply sep.tensor
  intro g
  rw [coactChange_eval]
  exact h g x

end

theorem ring_coactChange (h : Scalar.Extends K L e)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) (x : L ⊗[K] R) :
    Y.rep.coact (h.equiv x) = coactChange X.rep h.equiv.toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s x =>
    rw [show s ⊗ₜ[K] x = s • ((1 : L) ⊗ₜ[K] x) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
    rw [map_smul,map_smul,map_smul,h.equiv_one,coactChange_tmul]
    congr 1
    change Y.ρ (e x) = TensorProduct.map h.equiv.toLinearMap LinearMap.id
      (TensorProduct.AlgebraTensorModule.distribBaseChange K L R A
        ((1 : L) ⊗ₜ[K] X.ρ x))
    rw [he]
    generalize X.ρ x = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul x a =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,TensorProduct.map_tmul,
        h.coactionMap_tmul,AlgEquiv.toLinearMap_apply,h.equiv_one]
      rfl

theorem ring_actionChange (h : Scalar.Extends K L e)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (g : (G.extendField L).Point L) (x : L ⊗[K] R) :
    h.equiv (X.rep.onTest L (G.restrictPoint L L g) x) = Y.act g (h.equiv x) := by
  have hh := coactChange_eval X.rep h.equiv.toLinearMap g x
  rw [← ring_coactChange h he] at hh
  rw [← Y.act_rep]
  exact hh.symm


theorem coactChange_natural {M M' N N' : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] [AddCommGroup N] [Module L N]
    [AddCommGroup N'] [Module L N'] {W : G.Representation M} {W' : G.Representation M'}
    {f : M →ₗ[K] M'} {r : N →ₗ[L] N'}
    {T : L ⊗[K] M →ₗ[L] N} {T' : L ⊗[K] M' →ₗ[L] N'}
    (hf : W.Intertwines W' f)
    (ht : ∀ x, r (T x) = T' (f.baseChange L x)) (x : L ⊗[K] M) :
    TensorProduct.map r LinearMap.id (coactChange W T x) =
      coactChange W' T' (f.baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s x =>
    rw [LinearMap.baseChange_tmul,coactChange_tmul,coactChange_tmul,hf]
    generalize W.coact x = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul x a =>
      rw [TensorProduct.map_tmul,TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,TensorProduct.map_tmul,
        TensorProduct.map_tmul,TensorProduct.map_tmul,ht,LinearMap.baseChange_tmul]
      rfl

/-- Compatibility of inverse multiplication determines the extended coaction.
No hypothesis on points, of either group, is necessary. -/
theorem geometric_coaction (h : Scalar.Extends K L e)
    (hw : Generates w) (hz : Generates z) (a : i+p = j)
    {Z' : (G.extendField L).Representation (Omega V D j)}
    (hZ : Z.Intertwines X.rep (decode hw a))
    (hZ' : Z'.Intertwines Y.rep (decode hz a))
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (T : L ⊗[K] Omega U D j →ₗ[L] Omega V D j)
    (ht : ∀ x, decode hz a (T x) = h.equiv ((decode hw a).baseChange L x))
    (x : L ⊗[K] Omega U D j) :
    Z'.coact (T x) = coactChange Z T x := by
  apply tensor_injective (decode hz a) (decode_injective hz a)
  rw [← hZ',ht,ring_coactChange h he]
  exact (coactChange_natural (r := decode hz a) (T := T)
    (T' := h.equiv.toLinearMap) hZ ht x).symm

end PhaseTwo.CanonicalField
