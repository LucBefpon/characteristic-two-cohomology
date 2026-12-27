import PhaseTwo.ManuscriptSpringerRegular

/-!
# The leading velocity of a contracting curve
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

open Algebra.TensorProduct
variable [Infinite K] {x y : G.Point K} {v w : G.lie}

def Eigen (η : F.Y) (n : ℕ) (v : G.lie) : Prop :=
  ∀ t : Kˣ, localAd (F.T.τ (cocharacter η t)) v = ((t : K)^n) • v

def OrderAt (η : F.Y) (n : ℕ) (x : G.Point K) : Prop :=
  ∃ h : x ∈ F.T.rising η, Flat (arc h) n

def Profile (η : F.Y) (n : ℕ) (x : G.Point K) (v : G.lie) : Prop :=
  ∃ h : x ∈ F.T.rising η, Flat (arc h) n ∧
    ∀ b : A, ((arc h).eval b).coeff n = v.val.lin b

theorem arc_coeff (h : x ∈ F.T.rising η) (k : y ∈ F.T.rising η) (hn : 0 < n)
    (hp : Flat (arc h) n) (b : A) :
    ((arc h * arc k).eval b).coeff n = ((arc h).eval b).coeff n + ((arc k).eval b).coeff n := by
  suffices ((arc h * arc k).eval b).coeff n =
      ((arc h * 1).eval b).coeff n + ((1 * arc k).eval b).coeff n by simpa only [mul_one,one_mul]
  rw [Point.mul_eval,Point.mul_eval,Point.mul_eval]
  generalize G.Δ b = s
  induction s using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add,coeff_add,hu,hv]
    exact add_add_add_comm _ _ _ _
  | tmul u v =>
    rw [productMap_apply_tmul,productMap_apply_tmul,productMap_apply_tmul,
      coeff_pair hn (hp u),initial,initial,Point.one_eval,Point.one_eval,
      Polynomial.algebraMap_eq,coeff_mul_C,coeff_C_mul]

theorem Profile.mul (h : Profile η n x v) (k : Profile η n y w) (hn : 0 < n) :
    Profile η n (x*y) (v+w) := by
  obtain ⟨hx,hf,hv⟩ := h
  obtain ⟨hy,hg,hw⟩ := k
  refine ⟨(F.T.rising η).mul_mem hx hy,?_⟩
  rw [arc_mul hx hy]
  constructor
  · intro b i hi hil
    rw [arc_coeff hx hy hi (fun z j hj hj' => hf z j hj (hj'.trans hil)),
      hf b i hi hil,hg b i hi hil,add_zero]
  intro b
  rw [arc_coeff hx hy hn hf,hv,hw]
  rfl

theorem Profile.one (F : G.Flag) (η : F.Y) (hn : 0 < n) :
    Profile η n 1 (0 : G.lie) := by
  refine ⟨(F.T.rising η).one_mem,?_⟩
  rw [arc_one]
  constructor
  · intro b i hi _
    rw [Point.one_eval,Polynomial.algebraMap_eq,coeff_C,ite_eq_right hi.ne']
  intro b
  rw [Point.one_eval,Polynomial.algebraMap_eq,coeff_C,ite_eq_right hn.ne']
  rfl

theorem Profile.step (h : Profile η n x 0) (hn : 0 < n) : OrderAt η (n+1) x := by
  obtain ⟨hx,hf,hv⟩ := h
  exact ⟨hx,extend_flat hn hf hv⟩

end
end PhaseTwo.ManuscriptSpringer
