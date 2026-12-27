import RealizationHopf
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The coordinate algebra of a matrix subgroup and its Hopf maps -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.MatrixHull
open CharTwo Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
  (U : Subgroup (Module.End L M)ˣ)

def raw (s : Bool) : Module.Dual L (Module.End L M) →ₗ[L] (U → L) where
  toFun f u := f (if s then u.val.val else u.val⁻¹.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ring : Subalgebra L (U → L) :=
  Algebra.adjoin L (Set.range fun z : Bool × Module.Dual L (Module.End L M) => raw U z.1 z.2)

abbrev Coord := ↥(ring U)

def entry (s : Bool) : Module.Dual L (Module.End L M) →ₗ[L] Coord U where
  toFun f := ⟨raw U s f,Algebra.subset_adjoin ⟨(s,f),rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ev (u : U) : Coord U →ₐ[L] L where
  toFun a := a.val u
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem tests : Hopf.Tests (ev U) := fun _ _ h => Subtype.ext (funext h)

theorem entry_induction {p : Coord U → Prop} (gen : ∀ s f, p (entry U s f))
    (scalar : ∀ c, p (algebraMap L (Coord U) c)) (add : ∀ x y, p x → p y → p (x+y))
    (mul : ∀ x y, p x → p y → p (x*y)) (a : Coord U) : p a := by
  obtain ⟨a,ha⟩ := a
  refine Algebra.adjoin_induction (p := fun b hb => p ⟨b,hb⟩) ?_ scalar
    (fun a b ha hb => add ⟨a,ha⟩ ⟨b,hb⟩) (fun a b ha hb => mul ⟨a,ha⟩ ⟨b,hb⟩) ha
  rintro _ ⟨⟨s,f⟩,rfl⟩
  exact gen s f

theorem inv_mem (a : Coord U) : (fun x : U => ev U x⁻¹ a) ∈ ring U := by
  induction a using entry_induction U with
  | gen s f =>
    have h : (fun x : U => ev U x⁻¹ (entry U s f)) = raw U (!s) f := by
      funext x
      change f (if s then x.val⁻¹.val else (x.val⁻¹)⁻¹.val) = f (if !s then x.val.val else x.val⁻¹.val)
      cases s <;> simp only [Bool.not_true,Bool.not_false,inv_inv] <;> rfl
    rw [h];exact (entry U _ _).property
  | scalar c => exact (ring U).algebraMap_mem _
  | add _ _ h g => exact (ring U).add_mem h g
  | mul _ _ h g => exact (ring U).mul_mem h g

def inverse : Coord U →ₐ[L] Coord U where
  toFun a := ⟨_,inv_mem U a⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable [Module.Finite L M]

theorem finiteType : Algebra.FiniteType L (Coord U) := by
  let b := Module.finBasis L (Module.Dual L (Module.End L M))
  let T := Set.range fun z : Bool × Fin (Module.finrank L (Module.Dual L (Module.End L M))) =>
    raw U z.1 (b z.2)
  have he : ring U = Algebra.adjoin L T := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ ⟨⟨s,f⟩,rfl⟩
      change raw U s f ∈ Algebra.adjoin L T
      rw [← b.sum_repr f,map_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Subalgebra.smul_mem (Algebra.adjoin L T)
        (Algebra.subset_adjoin (show raw U s (b i) ∈ T from ⟨(s,i),rfl⟩)) _
    rintro _ ⟨⟨s,i⟩,rfl⟩
    exact (entry U s (b i)).property
  unfold Coord
  rw [he]
  exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

theorem entry_product (s : Bool) (f : Module.Dual L (Module.End L M)) :
    ∃ t : Coord U ⊗[L] Coord U,
      ∀ x y, productMap (ev U x) (ev U y) t = ev U (x*y) (entry U s f) := by
  let b := Module.finBasis L (Module.End L M)
  let l i := f.comp (LinearMap.mulLeft L (b i))
  have he (X Y : Module.End L M) : ∑ i, b.coord i X * l i Y = f (X*Y) := by
    conv_rhs => rw [← b.sum_repr X,Finset.sum_mul,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc,map_smul];rfl
  cases s with
  | true =>
    refine ⟨∑ i, entry U true (b.coord i) ⊗ₜ[L] entry U true (l i),fun x y => ?_⟩
    simp only [map_sum,productMap_apply_tmul]
    exact he x.val.val y.val.val
  | false =>
    refine ⟨∑ i, entry U false (l i) ⊗ₜ[L] entry U false (b.coord i),fun x y => ?_⟩
    simp only [map_sum,productMap_apply_tmul]
    change _ = f ((x.val*y.val)⁻¹.val)
    rw [mul_inv_rev,Units.val_mul,← he]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem has_delta (a : Coord U) : ∃ t : Coord U ⊗[L] Coord U,
    ∀ x y, productMap (ev U x) (ev U y) t = ev U (x*y) a := by
  induction a using entry_induction U with
  | gen s f => exact entry_product U s f
  | scalar c =>
    exact ⟨algebraMap L _ c,fun x y => by rw [AlgHom.commutes,AlgHom.commutes]⟩
  | add _ _ h g =>
    obtain ⟨t,ht⟩ := h
    obtain ⟨v,hv⟩ := g
    exact ⟨t+v,fun _ _ => by rw [map_add,ht,hv,map_add]⟩
  | mul _ _ h g =>
    obtain ⟨t,ht⟩ := h
    obtain ⟨v,hv⟩ := g
    exact ⟨t*v,fun _ _ => by rw [map_mul,ht,hv,map_mul]⟩

#print axioms finiteType
#print axioms has_delta
end PhaseTwo.Manuscript.Forms.Construction.MatrixHull
