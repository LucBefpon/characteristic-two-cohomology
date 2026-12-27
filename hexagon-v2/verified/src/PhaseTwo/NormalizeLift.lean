import PhaseTwo.RepIntegral
import PhaseTwo.GroundHomotopy

/-!
# Lifting a map through a square-bounded normalization

The denominator can be chosen separately for every integral element.
This also allows test schemes whose image meets the open orbit without
being dense in its closure.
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

theorem lift_unique [IsReduced R] [Nontrivial R] (hs : Local.Squares i.toRingHom)
    {f g : S →ₐ[K] R} (he : f.comp i = g.comp i) : f = g := by
  let : CharP R 2 := charP_of_injective_algebraMap (algebraMap K R).injective 2
  apply AlgHom.ext
  intro s
  obtain ⟨b,hb⟩ := hs s
  apply frobenius_inj R 2
  change (f s)^2 = (g s)^2
  rw [← map_pow,← map_pow,← hb]
  exact DFunLike.congr_fun he b

theorem lift_square [Nontrivial S] [IsReduced R] [Nontrivial R]
    (hi : Function.Injective i) (hs : Local.Squares i.toRingHom)
    (p : B →ₐ[K] R) (hp : ∀ s b, i b = s^2 → ∃ r, r^2 = p b) :
    ∃ f : S →ₐ[K] R, f.comp i = p := by
  let : CharP S 2 := charP_of_injective_algebraMap (algebraMap K S).injective 2
  let : CharP R 2 := charP_of_injective_algebraMap (algebraMap K R).injective 2
  let j := AlgEquiv.ofInjective i hi
  let d := j.symm.toRingHom.comp ((frobenius S 2).codRestrict i.range (fun s => hs s))
  have hd (s : S) : i (d s) = s^2 := congrArg Subtype.val (j.apply_symm_apply _)
  let q := p.toRingHom.comp d
  choose f hf using fun s => hp s (d s) (hd s)
  have h (s : S) : frobenius R 2 (f s) = q s := hf s
  have h₁ (b : B) : f (i b) = p b := by
    apply frobenius_inj R 2
    change (f (i b))^2 = (p b)^2
    rw [hf,← map_pow,hi (show i (d (i b)) = i (b^2) by rw [hd,map_pow])]
  refine ⟨{ toFun := f
            map_zero' := (frobenius_inj R 2) (by rw [h,map_zero,map_zero])
            map_one' := (frobenius_inj R 2) (by rw [h,map_one,map_one])
            map_mul' := fun a b => (frobenius_inj R 2) (by rw [h,map_mul,map_mul,h,h])
            map_add' := fun a b => (frobenius_inj R 2) (by rw [h,map_add,map_add,h,h])
            commutes' := fun a => by rw [← i.commutes a,h₁,p.commutes] },AlgHom.ext h₁⟩

theorem lift_fraction [Nontrivial S] [IsDomain R] [IsIntegrallyClosed R]
    (hi : Function.Injective i) (hs : Local.Squares i.toRingHom)
    (p : B →ₐ[K] R) (hp : ∀ s : S, ∃ a b, p b ≠ 0 ∧ s * i b = i a) :
    ∃ f : S →ₐ[K] R, f.comp i = p := by
  apply lift_square hi hs p
  intro s c hc
  obtain ⟨a,b,hb,he⟩ := hp s
  have h : c * b^2 = a^2 := hi (by rw [map_mul,map_pow,map_pow,hc,← mul_pow,he])
  have h' : p c * p b ^ 2 = p a ^ 2 := by rw [← map_pow,← map_mul,h,map_pow]
  have hd : p b ^ 2 ∣ p a ^ 2 := ⟨p c,((mul_comm _ _).trans h').symm⟩
  obtain ⟨r,hr⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  refine ⟨r,mul_right_cancel₀ (pow_ne_zero 2 hb) ?_⟩
  rw [h',hr,mul_pow,mul_comm]

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction S}

open Polynomial

theorem contract [IsAlgClosed K] (hn : Normalizes X Y i) (hc : A1Contractible K B) :
    A1Contractible K S := by
  obtain ⟨c,p,h₁,h₀⟩ := hc
  let := hn.target
  let := hn.normal
  let := polynomial_isIntegrallyClosed (R := S)
  let q := (mapAlgHom i).comp c
  have h₁' (b : B) : (q b).eval 1 = i b := by
    have hc' : (c b).eval 1 = b := DFunLike.congr_fun h₁ b
    change ((c b).map i.toRingHom).eval 1 = _
    rw [Scalar.eval_map_one,hc']
    rfl
  have h₀' (b : B) : (q b).eval 0 = algebraMap K S (p b) := by
    have hc' : (c b).eval 0 = algebraMap K B (p b) := DFunLike.congr_fun h₀ b
    change ((c b).map i.toRingHom).eval 0 = _
    rw [eval_map,← map_zero i.toRingHom,eval₂_at_apply,hc']
    exact i.commutes _
  obtain ⟨f,hf⟩ := lift_fraction hn.injective hn.squares q (by
    intro s
    obtain ⟨a,b,hb,he⟩ := hn.birational s
    refine ⟨a,b,fun hz => hb (hn.injective ?_),he⟩
    rw [← h₁',hz,eval_zero,map_zero])
  obtain ⟨v,hv⟩ := lift_square hn.injective hn.squares p
    (fun _ b _ => IsAlgClosed.exists_pow_nat_eq (p b) (by decide))
  have hf' (b : B) : f (i b) = q b := DFunLike.congr_fun hf b
  refine ⟨f,v,lift_unique hn.squares ?_,lift_unique hn.squares ?_⟩
  · apply AlgHom.ext
    intro b
    change (f (i b)).eval 1 = i b
    rw [hf',h₁']
  apply AlgHom.ext
  intro b
  change (f (i b)).eval 0 = algebraMap K S (v (i b))
  rw [hf',h₀',show v (i b) = p b from DFunLike.congr_fun hv b]

end
end PhaseTwo.Normalize
