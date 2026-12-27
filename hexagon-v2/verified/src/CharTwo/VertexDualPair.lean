import CharTwo.VertexDualValue
import CharTwo.CupCanonical

/-!
# Multiplication into the graded dual

An element with a nonzero coefficient in its multiplication pairing
with a basis vector is detected by a local class. The exponent of the
test monomial complements that coefficient to the corner of a box.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Canonical Free Regular MvPolynomial
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m n : ℕ} {i j p : ℤ} {x : R}
    [Fintype σ] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (M : Model U r Finset.univ d n) (P : Presentation K (Degree U) d w r g)
    (G : Grading (algebraMap K R) (Degree U)) (b : B)

theorem complement_degree {a c : σ →₀ ℕ} (hn : (Finset.univ : Finset σ).card = n)
    (hm : 0 < m) (he : a + c = corner σ m) (d : ℕ) :
    (d : ℤ) * Finsupp.degree a + (d : ℤ) * Finsupp.degree c =
      shift d m n - d*n := by
  rw [Finset.card_univ] at hn
  rw [← mul_add,← Nat.cast_add,← map_add,he,degree_corner σ m hm,hn,← mul_assoc,
    mul_sub,mul_one,sub_mul,mul_comm (d : ℤ) m]

variable [Fintype B]

def localClass (hx : x ∈ U.space (j+shift d m n)) : LocalCohomology U n j :=
  cls U n _ ⟨M.rep m x,cycle_of_closed P G (M.cycle hx)⟩

include P G in
theorem localClass_onto (z : LocalCohomology U n j) :
    ∃ m : ℕ, 0 < m ∧ ∃ (x : R) (hx : x ∈ U.space (j+shift d m n)),
      z = localClass M P G hx := by
  obtain ⟨y,rfl⟩ := cls_surjective U _ _ z
  obtain ⟨m,hm⟩ := closed_of_cycle P y.property
  obtain ⟨x,hx,hb⟩ := M.onto (closed_mono (Nat.le_succ _) hm)
  exact ⟨_,Nat.succ_pos _,x,hx,cls_eq P G (z := y)
    (y := ⟨_,cycle_of_closed P G (M.cycle hx)⟩) hb⟩

theorem localClass_zero (hx : x ∈ U.space (j+shift d m n))
    (h : x ∈ powerIdeal r Finset.univ m) : localClass M P G hx = 0 :=
  zero_of_boundary P G (z := ⟨_,cycle_of_closed P G (M.cycle hx)⟩) ((M.kernel hx).mpr h)

/-- The functional in the proposed generator degree. -/
def generator (p : ℤ) : Omega U n p := functional M P G b (-p)

theorem generator_apply (hm : 0 < m) (hx : x ∈ U.space (-(i+p)+shift d m n)) (a : U.space i) :
    generatorMap (generator M P G b p) i a (localClass M P G hx) = trace P b m (a.val*x) := by
  let y : cycles U n (-(i+p)) := ⟨_,cycle_of_closed P G (M.cycle hx)⟩
  have h : a.val*x ∈ U.space (-p+shift d m n) := by
    have := U.mul a.property hx
    rwa [show i+(-(i+p)+shift d m n) = -p+shift d m n by omega] at this
  have e : i + -(i+p) = -p := by omega
  apply functional_rep M P G b hm h (cycleMul n a e y)
  have hb := M.multiply hx a.property
  rw [e] at hb
  exact hb

theorem trace_word (l : B) {a c : σ →₀ ℕ} (he : a+c = corner σ m) :
    trace P b m (x * word r g (l,c)) = (P.coord b (x*g l)).coeff a := by
  rw [← one_smul K (word r g (l,c)),← word_smul,mul_left_comm,trace_apply,
    P.coord_mul_eval,← he,add_comm,coeff_monomial_mul,one_mul]

variable [IsDomain R]

theorem generator_injective (hp : (w b : ℤ)+p=(d : ℤ)*n) (i : ℤ) :
    Function.Injective (generatorMap (generator M P G b p) i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply Subtype.ext
  apply P.pairing_zero b
  intro l
  apply MvPolynomial.ext
  intro a
  change (P.coord b (y.val*g l)).coeff a = 0
  by_contra hn
  have he := P.coord_grade G (U.mul y.property (P.generator l)) b a hn
  let m := Finsupp.degree a + 1
  have hm : 0 < m := Nat.succ_pos _
  have ha : a ≤ corner σ m := corner_le fun i => Nat.lt_succ_of_le (Finsupp.le_degree i a)
  let c := corner σ m - a
  have hac : a+c = corner σ m := add_tsub_cancel_of_le ha
  have hd := complement_degree M.card hm hac d
  have hw : word r g (l,c) ∈ U.space (-(i+p)+shift d m n) := by
    have hh : (weight d w ((l,c) : Key σ B) : ℤ) = -(i+p)+shift d m n := by
      simp only [weight,Nat.cast_add,Nat.cast_mul]
      omega
    rw [← hh]
    exact P.term G _
  apply hn
  rw [← trace_word P b l hac,← generator_apply M P G b hm hw y,hy]
  rfl

end CharTwo.Vertex.Duality
