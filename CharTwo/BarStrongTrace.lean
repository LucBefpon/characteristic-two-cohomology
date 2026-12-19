import CharTwo.BarStrongLeading

/-!
# The top coordinate on the filtered ring
The coefficient of a generator of maximal shift kills every element
of strictly smaller filtration. Thus it reads the required value on
test products exactly, even if the chosen linear lift changes products
in lower degrees.
-/
noncomputable section
namespace CharTwo.Vertex.Transfer.Height

open Free Regular MvPolynomial FRegular
set_option autoImplicit false

variable {I σ B K C R : Type} [Field K] [CommRing C] [CommRing R] [Algebra K C] [Algebra K R]
  {J : Increasing K R} {H : ℤ → C → Prop} {E : Height K J H}
  {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C} {s : σ → R} {u : B → R}

namespace Lifts

variable [Fintype σ] [Fintype B] (U : E.Lifts d w r g s u)
  (Q : Coarse J d w s u) (hi : LinearIndependent K (word r g))

include U hi in
theorem coord_below (b : B) {x : R} (hx : x ∈ J.space ((w b : ℤ)-1)) : Q.coord b x = 0 := by
  by_cases h : w b = 0
  · rw [h,Nat.cast_zero,zero_sub,E.bottom,Submodule.mem_bot] at hx
    rw [hx,map_zero]
  let k := w b - 1
  have hk : (k : ℤ) = (w b : ℤ)-1 := by unfold k; omega
  rw [← hk] at hx
  apply MvPolynomial.ext
  intro a
  change Q.basis.repr x (b,a) = 0
  apply (U.exact_bound Q hi).mp hx
  change k < d * Finsupp.degree a + w b
  unfold k
  omega

include U hi in
theorem coord_of_symbol (b : B) {i : ℕ} (hiw : i ≤ w b)
    {z : C} {x y : R} (hx : E.A.Rep i z x) (hy : E.A.Rep i z y) : Q.coord b x = Q.coord b y := by
  have h : x-y ∈ J.space ((i : ℤ)-1) :=
    (J.term_eq_iff ⟨x,hx.choose⟩ ⟨y,hy.choose⟩).mp (hx.choose_spec.trans hy.choose_spec.symm)
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (U.coord_below Q hi b (J.mono (by omega) h)))

include U hi in
theorem coord_test (L : HeightChoice E) (G : Grading (algebraMap K C) H)
    {b : B} (hb : ∀ j, w j ≤ w b) {e n : ℕ} {f : C →+ C} {x : R} {z : C}
    (hx : E.A.Rep n z x) (hf : FLinear e f) (hz : f z = 1) (j : B) :
    Q.coord b (L.transported G e n f ((u j)^(2^e)*x)) = Q.coord b (u j) :=
  U.coord_of_symbol Q hi b (hb j) (L.transported_test G e n f hx (U.generator j) hf hz)
    (U.generator j)

end Lifts
end CharTwo.Vertex.Transfer.Height
