import PhaseTwo.ManuscriptEarlyKoszulProduct
import PhaseTwo.ManuscriptEarlyKoszulPresentation

/-! # Veronese restriction and free presentations -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]
variable [Fintype I] {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]
variable {C : Type} [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C]

variable {M : Parts R B} {N : Parts R C}

variable {p : ℕ}

omit [Fintype I] in
theorem stride_nonneg (hp : 0 < p) : 0 ≤ p • a ↔ 0 ≤ a := by
  constructor
  · intro h i
    have hh : 0 ≤ (p:ℤ)*a i := by simpa using h i
    exact nonneg_of_mul_nonneg_right hh (Nat.cast_pos.mpr hp)
  · exact fun h => nsmul_nonneg h _

def RingParts.stride (R : RingParts K A I) (hp : 0 < p) : RingParts K A I where
  part a := R (p • a)
  zero := by rw [smul_zero,R.zero]
  mul hu hv := by rw [smul_add];exact R.mul hu hv
  pos hu hn := (stride_nonneg hp).mp (R.pos hu hn)
  finite a := R.finite _

def Parts.stride (M : Parts R B) (hp : 0 < p) : Parts (R.stride hp) B where
  part a := M (p • a)
  mul hu hv := by rw [smul_add];exact M.mul hu hv
  pos hu hn := (stride_nonneg hp).mp (M.pos hu hn)
  finite a := M.finite _

omit [Fintype I] [IsScalarTower K A B] [IsScalarTower K A C] in
theorem Onto.stride (hp : 0 < p) {q : B →ₗ[A] C} (h : Onto M N q) :
    Onto (M.stride hp) (N.stride hp) q :=
  ⟨fun hx => h.mem hx,fun hy => h.lift hy⟩

omit [Fintype I] in
theorem stride_free (R : RingParts K A I) (X : Slots I) (hp : 0 < p) :
    (free R X).stride hp = prod (fun i => (R.reg.shift (X.deg i) (X.nn i)).stride hp) := rfl

theorem stride_linear_aux (hp : 0 < p) (hM : Linear M n r)
    (hs : ∀ j < n, Next R j)
    (hL : ∀ j ≤ n, ∀ (s : ℕ), (j = n → s = r) →
      ∀ (b : D I) (hb : 0 ≤ b), size b ≤ s → Linear ((R.reg.shift b hb).stride hp) j s) :
    Linear (M.stride hp) n r := by
  induction n generalizing r B with
  | zero =>
    apply (hM.generated.onto.stride hp).up
    · rw [stride_free]
      exact prod_linear _ (fun i => hL 0 le_rfl r (fun _ => rfl) _ _ (bases_bound M r i))
    · intro j hj
      omega
  | succ n ih =>
    apply (hM.generated.onto.stride hp).up
    · rw [stride_free]
      exact prod_linear _ (fun i => hL _ le_rfl r (fun _ => rfl) _ _ (bases_bound M r i))
    · intro j hj
      have hk := Generated.syzygy hM (fun m hm => hs m (by omega))
      refine (ih hk (fun l hl => hs l (by omega)) ?_).down (by omega)
      exact fun i hi s _ => hL i (by omega) s (by omega)

end
end PhaseTwo.Manuscript.Koszul
