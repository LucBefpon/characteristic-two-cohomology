import PhaseTwo.ManuscriptPicardRatio

/-!
# A determinant from left-equivariant operators on an orbit algebra
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical
open Module CharTwo CharTwo.AffineGroup.OrbitRank
open _root_.PhaseTwo.ManuscriptVolume _root_.PhaseTwo.OrbitFieldGradedLocal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K R A ι : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {p : R →ₐ[K] K} {f : R →ₐ[K] A}

open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped Matrix
variable {Y : AffineGroup K A} [Fintype ι]
    {D : ι → R →ₗ[K] A} {J : (ι → R) → A}

def Stable (Y : AffineGroup K A) (f : R →ₐ[K] A) : Prop :=
  ∀ (g : Y.Point K) (r : R), ∃ r', f r' = Y.regularL g (f r)

structure Operator (Y : AffineGroup K A) (f : R →ₐ[K] A) (v : R →ₗ[K] A) : Prop where
  leibniz : ∀ x y, v (x*y) = f x * v y + f y * v x
  equivariant : ∀ (g : Y.Point K) (x y : R), f y = Y.regularL g (f x) →
    v y = Y.regularL g (v x)

variable {v : R →ₗ[K] A}

theorem Operator.constant (h : Operator Y f v) (b : K) : v (algebraMap K R b) = 0 := by
  have he := h.leibniz 1 1
  rw [one_mul,map_one f,one_mul,eq_comm,add_eq_left] at he
  rw [Algebra.algebraMap_eq_smul_one,map_smul,he,smul_zero]

def Operator.tangent (_h : Operator Y f v) : tangentSpace (Y.ε.comp f) :=
  ⟨Y.ε.toLinearMap.comp v, fun a b => by
    change Y.ε (v (a*b)) = _
    rw [_h.leibniz,map_add,map_mul,map_mul]
    rfl⟩

def Independent (Y : AffineGroup K A) (D : ι → R →ₗ[K] A) : Prop :=
  ∀ c : ι → K, (∀ x : R, ∑ i, c i * Y.ε (D i x) = 0) → ∀ i, c i = 0

theorem dual_tuple (hi : Independent Y D) :
    ∃ s : ι → R, ∀ i j, Y.ε (D j (s i)) = if i = j then 1 else 0 := by
  let l : R →ₗ[K] (ι → K) := LinearMap.pi fun i => Y.ε.toLinearMap.comp (D i)
  let b := Pi.basisFun K ι
  have hl : Function.Surjective l := by
    rw [← LinearMap.dualMap_injective_iff,injective_iff_map_eq_zero]
    intro v hv
    have h (x : R) : ∑ i, v (b i) * Y.ε (D i x) = 0 := by
      have he : v (l x) = 0 := DFunLike.congr_fun hv x
      conv_rhs => rw [← he,← b.sum_repr (l x),map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
      simp only [b,Pi.basisFun_repr]
      rfl
    apply b.ext
    exact hi _ h
  choose s hs using fun i => hl (fun j => if i = j then 1 else 0)
  exact ⟨s,fun i j => congrFun (hs i) j⟩

theorem volume_unit (hi : Independent Y D) : ∃ s, Y.ε (volume D s) = 1 := by
  obtain ⟨s,hs⟩ := dual_tuple hi
  refine ⟨s,?_⟩
  change Y.ε.toRingHom (volume D s) = _
  rw [volume,RingHom.map_det,← Matrix.det_one (n := ι) (R := K)]
  congr 1
  ext i j
  rw [Matrix.one_apply]
  exact hs i j

theorem lower_bound [Algebra.FiniteType K R] (h : ∀ i, Operator Y f (D i))
    (hi : Independent Y D) :
    Fintype.card ι ≤ finrank K (tangentSpace (Y.ε.comp f)) := by
  obtain ⟨s,hs⟩ := dual_tuple hi
  exact (ManuscriptOrbit.Smooth.lower (fun i => (h i).tangent)
    (fun i => ⟨s i,hs i⟩)).1

def Moves (Y : AffineGroup K A) (f : R →ₐ[K] A) (J : (ι → R) → A) : Prop :=
  ∀ (g : Y.Point K) (s : ι → R), ∃ t, (∀ i, f (t i) = Y.regularL g (f (s i))) ∧
    J t = Y.regularL g (J s)

theorem volume_moves (h : ∀ i, Operator Y f (D i)) (hs : Stable Y f) :
    Moves Y f (volume D) := by
  intro g s
  choose t ht using fun i => hs g (s i)
  refine ⟨t,ht,?_⟩
  change _ = (Arc.leftPull g).toRingHom (volume D s)
  rw [volume,volume,RingHom.map_det]
  congr 1
  ext i j
  exact (h j).equivariant g _ _ (ht i)

theorem volume_frame (h : ∀ i, Operator Y f (D i)) (hs : Stable Y f)
    (hi : Independent Y D)
    (hd : ∀ g : A →ₐ[K] K, finrank K (tangentSpace (g.comp f)) = Fintype.card ι) :
    Frame f (volume D) := by
  refine ⟨volume_along (fun i => (h i).leibniz) (fun i => (h i).constant),hd,fun g => ?_⟩
  obtain ⟨s,h₁⟩ := volume_unit hi
  let x : Y.Point K := ⟨g⟩
  obtain ⟨t,_,ht⟩ := volume_moves h hs x s
  refine ⟨t,?_⟩
  change x.eval _ ≠ 0
  rw [ht,← Y.regular_apply,Y.regular_left,inv_mul_cancel,Y.regular_one,h₁]
  exact one_ne_zero

end PhaseTwo.ManuscriptPicard
