import PhaseTwo.ManuscriptSpringerBasis
import PhaseTwo.ManuscriptEarlyFormsRootPin
import CharTwo.SymbolOrbitRealized
import CharTwo.SymbolSchemeTorus

/-! # Corollary 10.3, detection on infinitesimal neighbourhoods -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

variable {R : Type} [CommRing R] [Algebra K R]

/-- Derivative at the augmentation of a pointed algebra. -/
def LeibnizAt (e : R →ₐ[K] K) (L : R →ₗ[K] K) : Prop :=
  ∀ x y, L (x*y) = e x * L y + e y * L x

theorem second_order (e : R →ₐ[K] K) (f : A →ₐ[K] R)
    (h : ∀ L, LeibnizAt e L → (∀ x, L (f x) = 0) → L = 0)
    (x : R) : ∃ y : A, x - f y ∈ (RingHom.ker e)^2 := by
  let m := RingHom.ker e
  let U := LinearMap.range f.toLinearMap ⊔ (m^2).restrictScalars K
  have ht : U = ⊤ := by
    by_contra hn
    obtain ⟨L,hn,hL⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
    have hf (y : A) : L (f y) = 0 :=
      hL ((le_sup_left : LinearMap.range f.toLinearMap ≤ U) ⟨y,rfl⟩)
    refine hn (h L (fun a b => ?_) hf)
    have ha (u : R) : u - algebraMap K R (e u) ∈ m := by
      rw [show m = _ from rfl,RingHom.mem_ker,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,
        sub_self]
    have hz : L ((a - algebraMap K R (e a)) * (b - algebraMap K R (e b))) = 0 := by
      apply hL
      apply (le_sup_right : (m^2).restrictScalars K ≤ U)
      rw [pow_two]
      exact Ideal.mul_mem_mul (ha a) (ha b)
    have hc (c : K) : L (algebraMap K R c) = 0 := by rw [← f.commutes];exact hf _
    rw [sub_mul,mul_sub,mul_sub,mul_comm a (algebraMap K R (e b)),← map_mul,← Algebra.smul_def,← Algebra.smul_def,
      map_sub,map_sub,map_sub,hc,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
    exact (sub_eq_zero.mp (by convert hz using 1;ring : L (a*b) - (e a * L b + e b * L a) = 0))
  have hx : x ∈ U := by rw [ht];trivial
  obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨y,by rw [AlgHom.toLinearMap_apply,add_sub_cancel_left];exact hz⟩

theorem on_power (m : Ideal R) (f : A →ₐ[K] R)
    (h : ∀ x, ∃ y, x - f y ∈ m^2) (n : ℕ) :
    ∀ x ∈ m^(n+1), ∃ y, x - f y ∈ m^(n+2) := by
  induction n with
  | zero => exact fun x _ => h x
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨c,hc⟩ := ih _ ha
      obtain ⟨d,hd⟩ := h b
      have hd' : f d ∈ m := by
        simpa only [sub_sub_cancel] using m.sub_mem hb (Ideal.pow_le_self (by decide : 2 ≠ 0) hd)
      refine ⟨c*d,?_⟩
      rw [map_mul,show a*b-f c*f d = a*(b-f d)+(a-f c)*f d by ring]
      apply Ideal.add_mem
      · rw [pow_add m (n+1) 2]
        exact Ideal.mul_mem_mul ha hd
      rw [show n+1+2 = n+2+1 from rfl,pow_succ]
      exact Ideal.mul_mem_mul hc hd'
    · intro a b ha hb
      obtain ⟨c,hc⟩ := ha
      obtain ⟨d,hd⟩ := hb
      exact ⟨c+d,by rw [map_add,add_sub_add_comm];exact Ideal.add_mem _ hc hd⟩


theorem artin_surjective (e : R →ₐ[K] K) (f : A →ₐ[K] R)
    (hm : IsNilpotent (RingHom.ker e))
    (h : ∀ L, LeibnizAt e L → (∀ x, L (f x) = 0) → L = 0) : Function.Surjective f := by
  intro x
  have he := second_order e f h
  have hs (n : ℕ) : ∃ y, x - f y ∈ (RingHom.ker e)^(n+2) := by
    induction n with
    | zero => exact he x
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := on_power _ f he (n+1) _ hy
      exact ⟨y+z,by rw [map_add,← sub_sub];exact hz⟩
  obtain ⟨n,hn⟩ := hm
  obtain ⟨y,hy⟩ := hs n
  rw [pow_add,hn,zero_mul] at hy
  exact ⟨y,(sub_eq_zero.mp hy).symm⟩

theorem artin_finite [Algebra.FiniteType K R] (e : R →ₐ[K] K)
    (hm : IsNilpotent (RingHom.ker e)) : Module.Finite K R := by
  obtain ⟨n,hn⟩ := hm
  have hi : Algebra.IsIntegral K R := by
    refine ⟨fun x => ?_⟩
    let y := x - algebraMap K R (e x)
    have hy : y ∈ RingHom.ker e := by
      rw [show y = _ from rfl,RingHom.mem_ker,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,
        sub_self]
    have hz := Ideal.pow_mem_pow hy n
    rw [hn] at hz
    have ht : IsIntegral K y :=
      ⟨Polynomial.X^n,Polynomial.monic_X_pow _,by rw [Polynomial.eval₂_pow,Polynomial.eval₂_X];exact hz⟩
    simpa only [y,sub_add_cancel] using ht.add
      (show IsIntegral K (algebraMap K R (e x)) from isIntegral_algebraMap)
  exact Algebra.IsIntegral.finite

end
end PhaseTwo.ManuscriptBound
