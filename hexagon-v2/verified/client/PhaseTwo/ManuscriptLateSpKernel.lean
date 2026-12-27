import PhaseTwo.ManuscriptLateSpPowers
import PhaseTwo.ManuscriptLateSpDetect

/-! # Theorem 12.6, the scheme kernel of a symplectic vector action

A commutator with a kernel point has zero jets of every order, so the
ground kernel is central. The torus calculation then leaves only the
identity. Applying the same argument in finite test rings removes
nilpotent kernel directions as well.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 790000
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : AffineGroup K B} {π : G.Hom H}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

omit [IsAlgClosed K] in
theorem commutes (red : G.Reductive) (h : Function.Injective π.tangent) {x : G.Point K}
    (hx : π.point x = 1) (y : G.Point K) : x*y = y*x := by
  let := red.domain
  let := Algebra.FiniteType.isNoetherianRing K A
  let u := base A x
  let z := u * G.generic * u⁻¹ * G.generic⁻¹
  have hu : π.point u = 1 := by
    change base A (π.point x) = 1
    rw [hx,base_one]
  have hz : π.point z = 1 := by
    dsimp only [z]
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,hu,inv_one,one_mul,mul_one,mul_inv_cancel]
  have he (t : G.Point K) : Point.extend t.eval z = x*t*x⁻¹*t⁻¹ := by
    change Point.extend t.eval (base A x * G.generic * (base A x)⁻¹ * G.generic⁻¹) = _
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,extend_base,extend_generic]
    rfl
  have hm : ∀ a ∈ G.m, z.eval a ∈ G.m := by
    intro a ha
    have hh := he 1
    rw [mul_one,mul_inv_cancel,inv_one,mul_one] at hh
    have hh' := congrArg (fun g : G.Point K => g.eval a) hh
    simp only [Point.extend_eval,Point.one_eval,Algebra.algebraMap_self_apply,(G.mem_m a).mp ha] at hh'
    exact hh'
  have h₁ : z = 1 := by
    apply one_of_vanish
    intro a ha
    have hn : G.m ≠ ⊤ := by
      intro hh
      have h₁ := (G.mem_m 1).mp (show (1:A) ∈ G.m by rw [hh]; exact Submodule.mem_top)
      rw [map_one] at h₁
      exact one_ne_zero h₁
    have hp : z.eval a ∈ ⨅ n : ℕ, G.m ^ n :=
      Ideal.mem_iInf.mpr fun n => all_powers h hz G.m hm n a ha
    rwa [Ideal.iInf_pow_eq_bot_of_isDomain G.m hn,Ideal.mem_bot] at hp
  have ht := he y
  rw [h₁,map_one] at ht
  have hh : x*y*x⁻¹ = y := mul_inv_eq_one.mp ht.symm
  exact mul_inv_eq_iff_eq_mul.mp hh

theorem injective_tests (h : Function.Injective π.tangent)
    (hk : ∀ x : G.Point K, π.point x = 1 → x = 1) :
    Function.Injective (π.point (R := R)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  let v : G.Point x.eval.range := ⟨x.eval.rangeRestrict⟩
  let e := x.eval.range.val
  have he : Point.extend e v = x := rfl
  have hv : π.point v = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    apply Subtype.ext
    have ht : Point.extend e (π.point v) = Point.extend e 1 := by
      rw [map_one]
      exact hx
    exact congrArg (fun y : H.Point R => y.eval b) ht
  let : Algebra.FiniteType K x.eval.range := Algebra.FiniteType.of_surjective x.eval.rangeRestrict (by
    rintro ⟨b,a,rfl⟩
    exact ⟨a,rfl⟩)
  let J := (⊥ : Ideal x.eval.range).radical
  have hm : ∀ a ∈ G.m, v.eval a ∈ J := by
    intro a ha
    apply (Vertex.vanishes_iff_radical K ⊥ _).mp
    intro f _
    have hg : Point.extend f v = 1 := hk _ (show Point.extend f (π.point v) = 1 by rw [hv,map_one])
    change (Point.extend f v).eval a = 0
    rw [hg,Point.one_eval,(G.mem_m _).mp ha,map_zero]
  let := Algebra.FiniteType.isNoetherianRing K x.eval.range
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := J) (J := ⊥) le_rfl
    (IsNoetherian.noetherian _)
  have hu : v = 1 := one_of_vanish fun a ha =>
    Ideal.mem_bot.mp (hn (all_powers h hv J hm n _ ha))
  rw [← he,hu,map_one]
end
end PhaseTwo.ManuscriptLate.Sp
