import PhaseTwo.NormalizeDeform

/-!
# Lowest terms of a rational square along the deformation

A denominator can vanish on the entire special orbit. Cancel its lowest
power of the parameter before specializing. Irreducibility of the torus
then propagates the differentiated identity to the identity element.
-/
namespace PhaseTwo.Normalize
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B S R : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {i : B →ₐ[K] S}

open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}

open Polynomial

theorem lowest {u v b : K[X]} {a : K} {m : ℕ} (hu : u^2 = v^2 * b)
    (hv : X^m ∣ v) (hb : b.eval 0 = a^2) : u.coeff m = v.coeff m * a := by
  obtain ⟨s,hs⟩ := hv
  have h : (X^m)^2 ∣ u^2 := ⟨s^2*b,by rw [hu,hs,mul_pow,mul_assoc]⟩
  obtain ⟨r,hr⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h
  have he : r^2 = s^2*b := by
    rw [hr,hs,mul_pow,mul_pow,mul_assoc] at hu
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) hu
  rw [hr,hs,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
  apply frobenius_inj K 2
  change r.eval 0 ^ 2 = (s.eval 0 * a)^2
  rw [← eval_pow,he,eval_mul,eval_pow,hb,mul_pow]

omit [CharP K 2] in
theorem first_term {ι : Type} (D : Set ι) (v : ι → K[X])
    (hv : ∃ t ∈ D, (v t).eval 1 ≠ 0) :
    ∃ m, (∀ t ∈ D, X^m ∣ v t) ∧ ∃ t ∈ D, (v t).coeff m ≠ 0 := by
  classical
  have h : ∃ m, ∃ t ∈ D, (v t).coeff m ≠ 0 := by
    obtain ⟨t,ht,hn⟩ := hv
    by_contra! he
    have hz : v t = 0 := by ext j; rw [he _ _ ht,coeff_zero]
    exact hn (by rw [hz,eval_zero])
  refine ⟨Nat.find h,fun t ht => X_pow_dvd_iff.mpr fun j hj => ?_,Nat.find_spec h⟩
  exact Classical.byContradiction fun hn => Nat.find_min h hj ⟨t,ht,hn⟩


open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Rep
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem field_restrict (sep : G.separating) {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range)
    {a b : A} (he : ∀ t ∈ F.T.τ.range, t.eval a = t.eval b)
    {t : G.Point K} (ht : t ∈ F.T.τ.range) :
    t.eval (Cartier.field G v a) = t.eval (Cartier.field G v b) := by
  rw [← G.regular_apply,← G.regular_apply,Cartier.value sep,Cartier.value sep]
  apply F.T.tangent_restrict hv
  intro u
  rw [← G.regular_apply,← G.regular_apply,G.regular_left,G.regular_left,inv_inv]
  exact he _ (F.T.τ.range.mul_mem ht ⟨u,rfl⟩)

theorem field_cancel (red : G.Reductive) {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range)
    {a b z : A} (ha : Cartier.field G v a = 0) (hb : Cartier.field G v b = 0)
    (hne : ∃ t ∈ F.T.τ.range, t.eval b ≠ 0)
    (he : ∀ t ∈ F.T.τ.range, t.eval a = t.eval b * t.eval z) :
    (1 : G.Point K).eval (Cartier.field G v z) = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let J := vanishIdeal (F.T.τ.range : Set (G.Point K))
  have hj : J.IsPrime := F.T.connected_points.prime
  have hm : b * Cartier.field G v z ∈ J := by
    intro t ht
    have ht' := field_restrict (F := F) (G.separating_of_smooth red.smooth) hv
      (a := a) (b := b*z) (fun k hk => by rw [he k hk,map_mul]) ht
    rw [Cartier.field_product,ha,hb,mul_zero,add_zero,map_zero] at ht'
    exact ht'.symm
  have hnb : b ∉ J := by
    obtain ⟨t,ht,h⟩ := hne
    exact fun h' => h (h' t ht)
  exact ((hj.mem_or_mem hm).resolve_left hnb) 1 F.T.τ.range.one_mem

end
end PhaseTwo.Normalize
