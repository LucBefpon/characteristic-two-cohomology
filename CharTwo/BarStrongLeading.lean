import CharTwo.BarStrongBasis
import CharTwo.BarStrongComponent

/-!
# The leading term of a transported homogeneous operator
The chosen linear identification is polynomial-linear. It need only
preserve multiplication in the top allowed degree. Transporting the
appropriate homogeneous component of a splitting still gives the
correct leading term on every test product.
-/
noncomputable section
namespace CharTwo.Vertex.Transfer.Height

open Free Regular MvPolynomial FRegular
set_option autoImplicit false

variable {I σ B K C R : Type} [Field K] [CommRing C] [CommRing R] [Algebra K C] [Algebra K R]
  {J : Increasing K R} {H : ℤ → C → Prop} {E : Height K J H}
  {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C} {s : σ → R} {u : B → R}


theorem power_rep {i : ℕ} {y : C} {a : R} (ha : E.A.Rep i y a) (q : ℕ) :
    E.A.Rep (↑(q*i) : ℤ) (y^q) (a^q) := by
  induction q with
  | zero =>
    rw [zero_mul,Nat.cast_zero,pow_zero,pow_zero]
    exact ⟨J.one, J.term_one.trans (map_one _).symm⟩
  | succ q ih =>
    rw [Nat.succ_mul,Nat.cast_add,pow_succ,pow_succ]
    exact ih.mul ha

namespace HeightChoice

variable (L : HeightChoice E) (G : Grading (algebraMap K C) H) (e n : ℕ) (f : C →+ C)

def transported : R →+ R :=
  L.equiv.toLinearMap.toAddMonoidHom.comp
    ((selectDegree G e n f).comp L.equiv.symm.toLinearMap.toAddMonoidHom)

theorem transported_apply (x : R) :
    transported L G e n f x = L.equiv (selectDegree G e n f (L.equiv.symm x)) := rfl

theorem input_symbol (x : C) (j : ℕ) :
    E.A.proj j (selectDegree G e n f x) = G.proj j (f (E.A.proj (2^e*j+n) x)) := by
  rw [E.projection G,E.projection G,selectDegree_apply,inputDegree,Nat.cast_add,Nat.cast_mul]

theorem transported_rep {i : ℕ} {z : C} {x : R} (hx : E.A.Rep (↑(2^e*i+n) : ℤ) z x) :
    E.A.Rep i (G.proj i (f z)) (transported L G e n f x) := by
  have hh : ∀ j, i < j → E.A.proj j (selectDegree G e n f (L.equiv.symm x)) = 0 := by
    intro j hj
    have hlt : 2^e*i+n < 2^e*j+n :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hj (by positivity)) n
    rw [input_symbol, L.leading hx _ hlt.le, ite_eq_right (ne_of_gt hlt), map_zero,map_zero]
  have h := L.highest hh
  rw [input_symbol,L.leading hx _ le_rfl,ite_eq_left rfl] at h
  exact h

theorem transported_test {i : ℕ} {z y : C} {x a : R}
    (hx : E.A.Rep n z x) (ha : E.A.Rep i y a) (hf : FLinear e f) (hz : f z = 1) :
    E.A.Rep i y (transported L G e n f (a^(2^e)*x)) := by
  have hm := (power_rep ha (2^e)).mul hx
  rw [← Nat.cast_add] at hm
  have h := L.transported_rep G e n f hm
  rw [hf,hz,mul_one,← E.projection G,ha.fixed] at h
  exact h

variable [CharP C 2]

theorem transported_polynomial (hl : ∀ k, L.equiv (word r g k) = word s u k)
    (hs : Submodule.span K (Set.range (word r g)) = ⊤)
    (hf : FLinear e f) (p : Poly σ K) (x : R) :
    transported L G e n f ((aeval s p)^(2^e)*x) = aeval s p * transported L G e n f x := by
  rw [transported_apply,transported_apply,← map_pow (aeval s),L.inverse_polynomial hl hs,
    map_pow (aeval r),selectDegree_linear G e n f hf,L.polynomial hl hs]

end HeightChoice

end CharTwo.Vertex.Transfer.Height
