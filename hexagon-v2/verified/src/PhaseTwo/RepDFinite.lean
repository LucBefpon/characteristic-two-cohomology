import PhaseTwo.RepDKernelLift
import PhaseTwo.ACEtale
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Infinitesimal lifting for finite algebras over a closed field

Square roots in a product of copies of the ground field are unique.
Across a square-zero ideal one can take a square root, lift arbitrarily
and square back. Conversely, the reduced quotient is split and thus
admits a section, which uniqueness forces to be inverse to reduction.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

open _root_.PhaseTwo.Etale CharTwo.PhaseTwo.AC

variable [CharP K 2] [IsAlgClosed K] {Q : Type} [CommRing Q] [Algebra K Q]

theorem split_square_bijective (h : SplitFiniteEtale K Q) :
    Function.Bijective fun x : Q => x ^ 2 := by
  obtain ⟨I,_,⟨e⟩⟩ := h
  constructor
  · intro x y h
    apply e.injective
    funext i
    have ht := congrArg e (show x ^ 2 = y ^ 2 from h)
    rw [map_pow,map_pow] at ht
    exact frobenius_inj K 2 (congrFun ht i)
  intro y
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (e y i) (by decide : 0 < 2)
  refine ⟨e.symm a,e.injective ?_⟩
  rw [map_pow,e.apply_symm_apply]
  exact funext ha

theorem split_square_lift (h : SplitFiniteEtale K Q) {z : R →ₐ[K] S}
    (hz : Function.Surjective z) (hn : (RingHom.ker z)^2 = ⊥)
    (u : Q →ₐ[K] S) : ∃! b : Q →ₐ[K] R, z.comp b = u := by
  obtain ⟨q,hq,hq'⟩ := square_map hz hn
  let t : Q →+* Q :=
    { toFun := fun x => x^2
      map_zero' := zero_pow (by decide : 2 ≠ 0)
      map_one' := one_pow _
      map_add' := AffineGroup.add_sq K
      map_mul' := fun _ _ => mul_pow _ _ _ }
  let e := RingEquiv.ofBijective t (split_square_bijective h)
  let f := q.comp (u.toRingHom.comp e.symm.toRingHom)
  have hf (x : Q) : f (x^2) = q (u x) := by
    change q (u (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  let b : Q →ₐ[K] R := {
    f with
    commutes' := fun k => by
      obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
      change f (algebraMap K Q (x ^ 2)) = _
      rw [map_pow,hf,u.commutes,← z.commutes,hq,map_pow] }
  refine ⟨b,?_,?_⟩
  · apply AlgHom.ext
    intro x
    obtain ⟨a,rfl⟩ := (split_square_bijective h).surjective x
    change z (f (a^2)) = u (a^2)
    rw [hf,hq',map_pow]
  intro c hc
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := (split_square_bijective h).surjective x
  change c (a^2) = f (a^2)
  rw [hf,map_pow,← hq,← AlgHom.comp_apply,hc]

theorem split_lift_order (h : SplitFiniteEtale K Q) (n : ℕ) :
    ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {z : R →ₐ[K] S}, Function.Surjective z → (RingHom.ker z)^(n+1) = ⊥ →
    ∀ u : Q →ₐ[K] S, ∃! b : Q →ₐ[K] R, z.comp b = u := by
  induction n with
  | zero =>
    intro R S _ _ _ _ z hz hn
    apply split_square_lift h hz
    rw [pow_one] at hn
    rw [hn,sq,Ideal.bot_mul]
  | succ n ih =>
    intro R S _ _ _ _ z hz hn u
    obtain ⟨T,_,_,p,y,he,hp,hy,hp',hy'⟩ := peel hz hn
    obtain ⟨v,hv,hv'⟩ := ih hy hy' u
    obtain ⟨b,hb,hb'⟩ := split_square_lift h hp hp' v
    subst z
    exact ⟨b,(congrArg (fun m => y.comp m) hb).trans hv,fun c hc => hb' _ (hv' _ hc)⟩

theorem split_lifts (h : SplitFiniteEtale K Q) : UniqueLifts K Q := by
  intro R S _ _ _ _ z hz hn
  obtain ⟨n,hn⟩ := hn
  exact split_lift_order h n hz (by rw [pow_succ,hn,zero_mul]; rfl)

theorem finite_lifts_iff_split [Module.Finite K Q] :
    UniqueLifts K Q ↔ SplitFiniteEtale K Q := by
  refine ⟨fun h => ?_,split_lifts⟩
  let I := (⊥ : Ideal Q).radical
  let z := Ideal.Quotient.mkₐ K I
  have hz : Function.Surjective z := Ideal.Quotient.mkₐ_surjective _ _
  let := Algebra.FiniteType.isNoetherianRing K Q
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := ⊥) le_rfl
    (IsNoetherian.noetherian _)
  have hnil : IsNilpotent (RingHom.ker z) :=
    ⟨n,by rw [show RingHom.ker z = I from Ideal.Quotient.mkₐ_ker K I];exact le_bot_iff.mp hn⟩
  let : IsReduced (Q ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp
    (⊥ : Ideal Q).radical_isRadical
  let : Module.Finite K (Q ⧸ I) := Module.Finite.of_surjective z.toLinearMap hz
  obtain ⟨f,hf,_⟩ := split_lifts (finiteEtale_of_reduced (K := K) (B := Q ⧸ I)) hz hnil (AlgHom.id K _)
  have he : f.comp z = AlgHom.id K Q := (h hz hnil z).unique
    (congrArg (fun m => m.comp z) hf) (AlgHom.comp_id _)
  have hinj : Function.Injective z := (show Function.LeftInverse f z from
    fun a => DFunLike.congr_fun he a).injective
  let := isReduced_of_injective z hinj
  exact finiteEtale_of_reduced

end PhaseTwo.Rep
