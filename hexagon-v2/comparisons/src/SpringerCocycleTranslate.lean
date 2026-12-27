import SpringerCocycleRational

/-!
# Translation of the rational primitive

All identities are cleared on the coordinate ring. Thus the extension
to products of generators only cancels a nonzero regular function.
No value is assigned to a quotient at a pole.
-/
noncomputable section
namespace SpringerCocycle
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open SpringerPinRatios
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : A}
    {c : G.Point K → G.Point K → K} {x y z : G.Point K} {i j : K}

def At (c : G.Point K → G.Point K → K) (a b : A) (y : G.Point K) (i : K) (x : G.Point K) :=
  (x*y).eval a * x.eval b = x.eval a * (x*y).eval b +
    x.eval b * (x*y).eval b * (i + c x y)

def Good (c : G.Point K → G.Point K → K) (a b : A) (y : G.Point K) (i : K) :=
  ∀ x : G.Point K, At c a b y i x

theorem at_iff {q : A} (hq : ∀ x, c x y = x.eval q) (x : G.Point K) :
    At c a b y i x ↔
    x.eval (G.rightPull y a * b - (a * G.rightPull y b +
      b * G.rightPull y b * (algebraMap K A i + q))) = 0 := by
  rw [map_sub,sub_eq_zero,map_add,map_mul,map_mul,map_mul,map_mul,map_add,AlgHom.commutes,
    Algebra.algebraMap_self_apply,eval_translate,eval_translate,← hq]
  rfl

theorem of_dense (h : Regular c)
    (test : ∀ f : A, (∀ x, At c a b y i x → x.eval f = 0) → f = 0) :
    Good c a b y i := by
  obtain ⟨q,hq⟩ := h.slice y
  intro x
  rw [at_iff hq]
  rw [test _ (fun x hx => (at_iff hq x).mp hx),map_zero]

theorem Good.mul (h : Regular c) (sep : G.separating) [IsDomain A] (hb : b ≠ 0)
    (hy : Good c a b y i) (hz : Good c a b z j) : Good c a b (y*z) (i+j+c y z) := by
  apply of_dense h
  intro f hf
  apply mul_right_cancel₀ (Minor.right_ne y hb)
  apply sep
  intro x
  rw [map_mul,map_mul,map_zero,zero_mul,eval_translate]
  by_cases hn : (x*y).eval b = 0
  · rw [hn,mul_zero]
  suffices ht : At c a b (y*z) (i+j+c y z) x by rw [hf x ht,zero_mul]
  specialize hy x
  specialize hz (x*y)
  unfold At at hy hz ⊢
  rw [mul_assoc x y z] at hz
  apply mul_right_cancel₀ hn
  linear_combination (x*(y*z)).eval b * hy + x.eval b * hz +
    (x.eval b * (x*y).eval b * (x*(y*z)).eval b) * h.law x y z

theorem Good.inv (h : Normalized F.T c) (hy : Good c a b y i) :
    Good c a b y⁻¹ (-i-c y y⁻¹) := by
  intro x
  specialize hy (x*y⁻¹)
  unfold At at hy ⊢
  rw [inv_mul_cancel_right] at hy
  have e := h.law (x*y⁻¹) y y⁻¹
  rw [inv_mul_cancel_right,mul_inv_cancel,h.one_right] at e
  linear_combination -hy - (x.eval b * (x*y⁻¹).eval b) * e

def translations [IsDomain A] (h : Normalized F.T c) (sep : G.separating)
    (a : A) (hb : b ≠ 0) : Subgroup (G.Point K) where
  carrier := {y | ∃ i, Good c a b y i}
  one_mem' := by
    refine ⟨0,fun x => ?_⟩
    rw [At,mul_one,h.one_right,add_zero,mul_zero,add_zero]
  mul_mem' := by
    rintro y z ⟨_,hy⟩ ⟨_,hz⟩
    exact ⟨_,hy.mul h.toRegular sep hb hz⟩
  inv_mem' := by
    rintro y ⟨_,hy⟩
    exact ⟨_,hy.inv h⟩

structure Chart (d : F.Data) (c : G.Point K → G.Point K → K) (a b : A) : Prop where
  nonzero : b ≠ 0
  value : ∀ l ∈ F.T.rising (-d.twiceRho), ∀ u ∈ F.T.half d.twiceRho,
    (l*u).eval a = (l*u).eval b * c l u

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem Chart.halves (q : Chart d c a b) (h : Normalized F.T c)
    {l u : G.Point K} (hl : l ∈ F.T.half (-d.twiceRho)) (hu : u ∈ F.T.half d.twiceRho) :
    (l*u).eval a = (l*u).eval b * c l u := by
  obtain ⟨_,⟨t,rfl⟩,v,hv,rfl⟩ := F.T.half_mem.mp hl
  have hm := F.T.rising_normal (-d.twiceRho) _ ⟨t,rfl⟩ _ hv
  have ht := (F.T.half d.twiceRho).mul_mem (F.T.torus_half _ ⟨t,rfl⟩) hu
  have e := q.value _ hm _ ht
  rw [mul_assoc _ (F.T.τ t)⁻¹,inv_mul_cancel_left] at e
  rw [h.outer_left]
  have he := h.middle (F.T.τ t * v * (F.T.τ t)⁻¹) t u
  rw [inv_mul_cancel_right,h.outer_left] at he
  rw [he]
  exact e

theorem Chart.at (q : Chart d c a b) (h : Normalized F.T c)
    {l u m w : G.Point K} (hl : l ∈ F.T.half (-d.twiceRho)) (hu : u ∈ F.T.half d.twiceRho)
    (hm : m ∈ F.T.half (-d.twiceRho)) (hw : w ∈ F.T.half d.twiceRho) (he : u*y = m*w)
    (hi : c m w - c u y = i) : At c a b y i (l*u) := by
  have e := h.change hl hm he
  have ef : (l*u)*y = (l*m)*w := by rw [mul_assoc,he,←mul_assoc]
  rw [At,ef,q.halves h ((F.T.half _).mul_mem hl hm) hw,q.halves h hl hu,←hi]
  linear_combination -((l*u).eval b * (l*m*w).eval b) * e

variable [Algebra.FiniteType K A] [IsDomain A]

theorem Chart.upper (q : Chart d c a b) (g : Geometry d) (h : Normalized F.T c)
    (hy : y ∈ F.T.half d.twiceRho) : Good c a b y 0 := by
  apply of_dense h.toRegular
  intro f hf
  apply BigCell.dense g
  intro l hl t u hu
  rw [mul_assoc]
  apply hf
  have hu' := (F.T.half d.twiceRho).mul_mem (F.T.torus_half _ ⟨t,rfl⟩)
    (F.T.rising_half _ (upper_le g hu))
  exact q.at h (F.T.rising_half _ (lower_le g hl)) hu' (Subgroup.one_mem _)
    (Subgroup.mul_mem _ hu' hy) (one_mul _).symm (by rw [h.one_left,h.half hu' hy,sub_self])

#print axioms Good.mul
#print axioms Chart.halves
#print axioms Chart.upper
end SpringerCocycle
