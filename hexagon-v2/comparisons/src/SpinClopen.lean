import SpinIdentityComponent
import CharTwo.VertexSymmetricCotangent
import PhaseTwo.ManuscriptPicardConormal

/-!
# Full tangent space detects a clopen subgroup scheme

The ambient affine group is allowed to be nonreduced.  The conormal
splitting for a smooth quotient kills the fibre of its ideal at 1.
Translating a Nakayama annihilator across the subgroup gives a single
idempotent cutting it out over *all* test rings.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptPicard.Unipotent
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K B R : Type} [Field K] [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {H : AffineGroup K B} {U : Subgroup (H.Point K)}

theorem ideal_conormal (hs : (Hull.scheme U).Smooth)
    (ht : Function.Surjective (Hull.incl U).tangent) :
    Hull.ideal U ≤ H.m * Hull.ideal U := by
  obtain ⟨d,hd,hi,_⟩ := Depth.split_conormal (Hull.onto U) hs (Hull.scheme U).ε
  have hz {b : B} (hb : b ∈ H.m ^ 2) : d b = 0 := by
    rw [pow_two] at hb
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro x hx y hy
      rw [hd]
      change H.ε x • d y + H.ε y • d x = 0
      rw [(H.mem_m _).mp hx,(H.mem_m _).mp hy,zero_smul,zero_smul,add_zero]
    intro a b ha hb
    rw [map_add,ha,hb,add_zero]
  intro b hb
  have hm : b ∈ H.m ^ 1 := by rw [pow_one]; exact vanishIdeal_le U hb
  have hj : H.jetCovector b = 0 := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := ht v
    rw [jetCovector_apply,Hom.tangent_apply,Hull.pull,(Hull.zero_iff _ _).mpr hb,map_zero]
    rfl
  have hk : RingHom.ker (Hull.π U) = Hull.ideal U :=
    Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem
  change b ∈ H.m * Hull.ideal U
  rw [← hk]
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((hi b (Ideal.Quotient.eq_zero_iff_mem.mpr hb)).symm.trans
    (hz ((H.jetCovector_ker hm).mp hj)))

theorem right_stable {x : H.Point K} (hx : InSubgroup U x) {a : B} (ha : a ∈ Hull.ideal U) :
    H.rightPull x a ∈ Hull.ideal U := by
  intro y hy
  have hy' : InSubgroup U y := fun _ hf => hf _ hy
  rw [translated]
  exact hy'.mul hx a ha

theorem right_annihilator {x : H.Point K} (hx : InSubgroup U x)
    {t : B} (ht : t ∈ (Hull.ideal U).annihilator) :
    H.rightPull x⁻¹ t ∈ (Hull.ideal U).annihilator := by
  apply Submodule.mem_annihilator.mpr
  intro a ha
  have he : t * H.rightPull x a = 0 := Submodule.mem_annihilator.mp ht _ (right_stable hx ha)
  have h := congrArg (H.rightPull x⁻¹) he
  rw [map_mul,← AlgHom.comp_apply (H.rightPull x⁻¹) (H.rightPull x),← H.rightPull_mul,
    inv_mul_cancel,H.rightPull_one,AlgHom.id_apply,map_zero] at h
  exact h

structure Cut (U : Subgroup (H.Point K)) (e : B) : Prop where
  mem : e ∈ Hull.ideal U
  idem : e^2 = e
  fixes : ∀ b ∈ Hull.ideal U, e * b = b

theorem clopen [Algebra.FiniteType K B] [IsAlgClosed K] (hs : (Hull.scheme U).Smooth)
    (ht : Function.Surjective (Hull.incl U).tangent) : ∃ e : B, Cut U e := by
  let := Algebra.FiniteType.isNoetherianRing K B
  let I := Hull.ideal U
  obtain ⟨t,ht₁,ht₂⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul H.m I
    (Ideal.fg_of_isNoetherianRing I) (ideal_conormal hs ht)
  have ht' : t ∈ I.annihilator := Submodule.mem_annihilator.mpr ht₂
  have hu : I ⊔ I.annihilator = ⊤ := by
    by_contra hn
    obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨f,hf⟩ := Vertex.maximal_character K M
    let x : H.Point K := ⟨f⟩
    have hm' : I ⊔ I.annihilator ≤ RingHom.ker x.eval := by rw [show x.eval = f from rfl,hf]; exact hm
    have hx : InSubgroup U x := fun _ ha => hm' (Submodule.mem_sup_left ha)
    have he : x.eval (H.rightPull x⁻¹ t) = 0 :=
      hm' (Submodule.mem_sup_right (right_annihilator hx ht'))
    rw [translated,mul_inv_cancel] at he
    have h1 := (H.mem_m _).mp ht₁
    rw [map_sub,map_one,sub_eq_zero] at h1
    exact one_ne_zero (h1.symm.trans he)
  obtain ⟨e,he,d,hd,hed⟩ := Submodule.mem_sup.mp (show (1 : B) ∈ I ⊔ I.annihilator from
    hu.symm ▸ Submodule.mem_top)
  have h (b : B) (hb : b ∈ I) : e*b = b := by
    have hz : d*b = 0 := Submodule.mem_annihilator.mp hd _ hb
    exact (show e*b = (e+d)*b by rw [add_mul,hz,add_zero]).trans (by rw [hed,one_mul])
  exact ⟨e,he,(pow_two _).trans (h e he),h⟩

namespace Cut
variable {e : B} (h : Cut U e)
include h

theorem counit : H.ε e = 0 := (H.mem_m _).mp (vanishIdeal_le U h.mem)

theorem test (x : H.Point R) : InSubgroup U x ↔ x.eval e = 0 := by
  refine ⟨fun hx => hx _ h.mem,fun hx a ha => ?_⟩
  rw [← h.fixes a ha,map_mul,hx,zero_mul]

theorem in_closure {x : H.Point K} (hx : x ∈ component H) : InSubgroup U x := by
  rw [h.test]
  have he : OnDomains H e := by
    intro S _ _ _ y
    rw [←map_pow,h.idem]
  exact (hx e he).trans h.counit

theorem ideal_eq (hu : U ≤ component H) : Hull.ideal U = Hull.ideal (component H) := by
  apply le_antisymm
  · intro b hb x hx
    exact h.in_closure hx b hb
  intro b hb x hx
  exact hb _ (hu hx)

theorem test_component (hu : U ≤ component H) (x : H.Point R) :
    x ∈ ((Hull.incl (component H)).point (R := R)).range ↔
    ∀ b : B, b^2 = b → x.eval b = (1 : H.Point R).eval b := by
  constructor
  · rintro ⟨y,rfl⟩ b hb
    exact domain_value y b (fun S _ _ _ z => by rw [←map_pow,hb])
  intro hx
  have he : x.eval e = 0 := by rw [hx _ h.idem,Point.one_eval,h.counit,map_zero]
  apply (Hull.points _ _).mpr
  intro b hb
  exact (h.test x).mpr he _ (show b ∈ Hull.ideal U from (h.ideal_eq hu).symm ▸ hb)

end Cut
end
end PhaseTwo.ManuscriptLate.SpinComparison
