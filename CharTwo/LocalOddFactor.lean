import CharTwo.LocalTorusDiagonal
import Mathlib.LinearAlgebra.Determinant

/-!
# Removing odd factors of the exponent on a connected subgroup

For the geometric sum at the qth power of a matrix, the determinant
is regular and its value at the identity is one when d is odd. Hence
if all qdth powers are trivial then all qth powers are trivial.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {B : Subgroup (G.Point K)} {π : Action K B V}

theorem RegularOn.power (reg : RegularOn π) (m : ℕ) (v : V) (e : V →ₗ[K] K) :
    ∃ a : A, ∀ b : B, b.val.eval a = e ((π b ^ m) v) := by
  obtain ⟨a,ha⟩ := reg v e
  refine ⟨(G.generic ^ m).eval a,fun b => ?_⟩
  rw [← Point.extend_eval,map_pow,extend_generic,← map_pow]
  exact ha (b^m)

theorem RegularOn.geo_det [Module.Finite K V] (reg : RegularOn π) (q d : ℕ) :
    ∃ a : A, ∀ b : B, b.val.eval a =
      LinearMap.det (∑ i ∈ Finset.range d, (π b ^ q)^i) := by
  let u := Module.finBasis K V
  choose c hc using fun i j l => reg.power (q*l) (u j) (u.coord i)
  let N : Matrix _ _ A := Matrix.of fun i j => ∑ l ∈ Finset.range d, c i j l
  refine ⟨N.det,fun b => ?_⟩
  rw [AlgHom.map_det,← LinearMap.det_toMatrix u]
  congr 1
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply]
  change b.val.eval (∑ l ∈ Finset.range d, c i j l) = u.coord i _
  simp only [map_sum,hc,LinearMap.sum_apply,pow_mul]

variable [Algebra.FiniteType K A]

theorem Connected.generic_eq (hc : G.Connected (B : Set (G.Point K))) (a : A)
    (ha : G.ε a ≠ 0) (c : A)
    (hv : ∀ b : B, b.val.eval a ≠ 0 → b.val.eval c = 0) : ∀ b : B, b.val.eval c = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  have hm : a*c ∈ vanishIdeal (B : Set (G.Point K)) := by
    intro x hx
    rw [map_mul,mul_eq_zero]
    exact or_iff_not_imp_left.mpr (hv ⟨x,hx⟩)
  exact fun b => ((hc.prime.mem_or_mem hm).resolve_left fun h => ha (h 1 B.one_mem)) b b.property

theorem Connected.power_reduction [Module.Finite K V] [CharP K 2]
    (hc : G.Connected (B : Set (G.Point K))) (reg : RegularOn π) (q d : ℕ) (hd : Odd d)
    (hp : ∀ b : B, π b ^ (q*d) = 1) : ∀ b : B, π b ^ q = 1 := by
  let D (b : B) := ∑ i ∈ Finset.range d, (π b ^ q)^i
  obtain ⟨a,ha⟩ := reg.geo_det q d
  have h1 : D 1 = 1 := by
    simp only [D,map_one,one_pow,Finset.sum_const,Finset.card_range]
    obtain ⟨k,hk⟩ := hd
    rw [hk,add_nsmul,one_nsmul,mul_nsmul,two_nsmul,Vertex.twice (K := K),smul_zero,zero_add]
  have hn : G.ε a ≠ 0 := by
    have he : G.ε a = LinearMap.det (D 1) := ha 1
    rw [he,h1,map_one]
    exact one_ne_zero
  have hi (b : B) (h : b.val.eval a ≠ 0) : π b ^ q = 1 := by
    have hker : (D b).ker = ⊥ := by
      by_contra hm
      exact h ((ha b).trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hm))
    have hh : D b * (π b ^ q - 1) = 0 := by
      unfold D
      rw [geom_sum_mul,← pow_mul,hp,sub_self]
    apply sub_eq_zero.mp
    apply LinearMap.ext
    intro v
    exact LinearMap.ker_eq_bot'.mp hker _ (LinearMap.congr_fun hh v)
  intro b
  apply LinearMap.ext
  intro v
  by_contra! hv
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr hv)
  obtain ⟨c,hc'⟩ := reg.power q v e
  have hz := hc.generic_eq a hn (c - algebraMap K A (e v)) (fun g hg => by
    rw [map_sub,hc',hi g hg,one_apply_eq_self,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]) b
  rw [map_sub,hc',AlgHom.commutes,Algebra.algebraMap_self_apply] at hz
  apply he
  rwa [map_sub,one_apply_eq_self]

end
end CharTwo.AffineGroup
