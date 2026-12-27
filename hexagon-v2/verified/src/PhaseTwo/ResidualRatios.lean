import PhaseTwo.ResidualFrame

/-!
# Descent of the slice coordinates

For a point of the principal open in the quotient, normalized lifts have
prescribed values, even if they are given over an extension algebra.
Cancel a complementary monomial after evaluating the invariant product.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [Infinite K] {r : ℕ} {T : G.Torus r} {a b : A} {i j : Lattice r}

namespace Frame
variable (d : Frame T) {p : G.rightInvariants T.τ.range →ₐ[K] R}

omit [Infinite K] in
theorem monomials (i : Lattice r) :
    ∃ c : A, ∃ b : G.rightInvariants T.τ.range, Weight T i c ∧
      (∀ {R : Type} [CommRing R] [Algebra K R] (x : G.Point R),
        d.Fixed x → x.eval c = x.eval b.val) ∧
      (∀ {R : Type} [CommRing R] [Algebra K R] (p : G.rightInvariants T.τ.range →ₐ[K] R),
        IsUnit (p d.disc) → IsUnit (p b)) := by
  let c (k : Fin r) := d.u k ^ (i k).toNat * d.v k ^ (-i k).toNat
  let b (k : Fin r) := d.pair k ^ (-i k).toNat
  refine ⟨∏ k, c k, ∏ k, b k,?_,?_,?_⟩
  · have h (k : Fin r) : Weight T (i k • Torus.chartIndex k) (c k) := by
      have he : (i k).toNat • Torus.chartIndex k + (-i k).toNat • -Torus.chartIndex k =
          i k • Torus.chartIndex k := by
        rw [smul_neg,← sub_eq_add_neg,← natCast_zsmul,← natCast_zsmul,← sub_smul]
        congr 1
        omega
      rw [← he]
      exact ((d.up k).pow _).mul ((d.down k).pow _)
    exact Torus.chartIndex_sum i ▸ Weight.prod Finset.univ (v := c)
      (k := fun k => i k • Torus.chartIndex k) (fun k _ => h k)
  · intro R _ _ x hx
    change x.eval _ = (x.eval.comp (G.rightInvariants T.τ.range).val) _
    rw [map_prod,map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    change x.eval (c k) = x.eval ((d.u k * d.v k)^_)
    dsimp only [c]
    rw [map_mul,map_pow,map_pow,map_pow,map_mul,hx,one_pow,one_mul,one_mul]
  intro R _ _ f hf
  rw [map_prod,IsUnit.prod_iff]
  exact fun k _ => by rw [show b k = d.pair k ^ _ from rfl,map_pow]; exact (d.units hf k).pow _

omit [Infinite K] in
theorem prescribed (hp : IsUnit (p d.disc)) (ha : Weight T i a) :
    ∃ z : R, ∀ {S : Type} [CommRing S] [Algebra K S] (j : R →ₐ[K] S) (x : G.Point S),
      d.Fixed x → x.eval.comp (G.rightInvariants T.τ.range).val = j.comp p → x.eval a = j z := by
  obtain ⟨c,b,hc,he,hu⟩ := d.monomials (-i)
  let q : G.rightInvariants T.τ.range := ⟨a*c,ha.cancel hc⟩
  obtain ⟨z,hz⟩ := (hu p hp).exists_right_inv
  refine ⟨p q * z,?_⟩
  intro S _ _ j x hx hf
  have hf' (b : G.rightInvariants T.τ.range) : x.eval b.val = j (p b) := DFunLike.congr_fun hf b
  have hz' : x.eval c * j z = 1 := by rw [he x hx,hf',← map_mul,hz,map_one]
  rw [map_mul,← hf']
  change x.eval a = x.eval (a*c) * _
  rw [map_mul,mul_assoc,hz',mul_one]

theorem all_values (hp : IsUnit (p d.disc)) (a : A) :
    ∃ z : R, ∀ {S : Type} [CommRing S] [Algebra K S] (j : R →ₐ[K] S) (x : G.Point S),
      d.Fixed x → x.eval.comp (G.rightInvariants T.τ.range).val = j.comp p → x.eval a = j z := by
  choose u hu using fun i => d.prescribed hp (weight_component T i a)
  refine ⟨∑ i ∈ (split T).support a, u i,?_⟩
  intro S _ _ j x hx he
  conv_lhs => rw [← (split T).sum_proj a,map_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hu i j x hx he

theorem unique (hp : IsUnit (p d.disc)) {x y : G.Point R}
    (hx : d.Fixed x) (hy : d.Fixed y)
    (fx : x.eval.comp (G.rightInvariants T.τ.range).val = p)
    (fy : y.eval.comp (G.rightInvariants T.τ.range).val = p) : x = y := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨_,h⟩ := d.all_values hp a
  exact (h (AlgHom.id K R) x hx fx).trans (h (AlgHom.id K R) y hy fy).symm

end Frame

end
end PhaseTwo.Residual
