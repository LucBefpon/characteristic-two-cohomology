import PhaseTwo.ManuscriptSpringerDivisors

/-!
# Descent of divisors of a product of simple-root coordinates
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

open MvPolynomial

variable {f : A →ₐ[K] MvPolynomial σ K} {u v : MvPolynomial σ K} {m : ℕ}

def Descends (f : A →ₐ[K] MvPolynomial σ K) (n : ℕ) (u : MvPolynomial σ K) : Prop :=
  ∀ w : MvPolynomial σ K, w ∣ u → ∃ a : A, f a = w^n

theorem range_unit (f : A →ₐ[K] MvPolynomial σ K) (n : ℕ) (h : IsUnit u) :
    ∃ a : A, f a = u^n := by
  obtain ⟨c,hc⟩ := unit_constant (h.pow n)
  exact ⟨_,(f.commutes c).trans hc.symm⟩

theorem Descends.unit (f : A →ₐ[K] MvPolynomial σ K) (n : ℕ) (h : IsUnit u) :
    Descends f n u :=
  fun _ hd => range_unit _ _ (isUnit_of_dvd_unit hd h)

theorem Descends.indeterminate (i : σ) (a : A) (ha : f a = (X i)^n) :
    Descends f n (X i) := by
  rintro w ⟨y,hy⟩
  rcases (variable_irreducible (K := K) i).2 hy with h|h
  · exact range_unit _ _ h
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp h
  have hu : IsUnit z := isUnit_iff_exists_inv.mpr ⟨y,(mul_comm _ _).trans hz⟩
  obtain ⟨b,hb⟩ := range_unit f n hu
  exact ⟨a*b,by rw [map_mul,ha,hb,←mul_pow,hy,mul_assoc,hz,mul_one]⟩

theorem Descends.mul (hu : Descends f n u) (hv : Descends f n v) : Descends f n (u*v) := by
  intro w hw
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hw
  obtain ⟨a,ha⟩ := hu x hx
  obtain ⟨b,hb⟩ := hv y hy
  exact ⟨a*b,by rw [map_mul,ha,hb,mul_pow]⟩

theorem Descends.pow (hu : Descends f n u) (m : ℕ) : Descends f n (u^m) := by
  induction m with
  | zero => rw [pow_zero]; exact .unit _ _ isUnit_one
  | succ m ih => rw [pow_succ]; exact ih.mul hu

theorem Descends.prod {s : Finset ι} {b : ι → MvPolynomial σ K}
    (h : ∀ i ∈ s, Descends f n (b i)) : Descends f n (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .unit _ _ isUnit_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Descends.dvd (hf : Function.Injective f) {a b : A} (h : Descends f n (f b))
    (ha : f a ∣ f b) : a^n ∣ b^n := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨c,hc⟩ := h z (dvd_of_mul_left_eq (f a) hz.symm)
  exact ⟨c,hf (by rw [map_mul,map_pow,map_pow,hc,hz,mul_pow])⟩

end
end PhaseTwo.ManuscriptSpringer
