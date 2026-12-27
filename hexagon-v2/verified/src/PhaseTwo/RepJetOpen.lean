import PhaseTwo.RepJetNear
import PhaseTwo.RepJetFrobeniusLift

/-!
# Openness of the infinitesimal lifting test

For a map of finite type algebras the displayed principal open is a
neighbourhood of the given point, valid even for nonreduced algebras.
The common denominator for relative Frobenius is produced before taking
any localisation.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open _root_.PhaseTwo.Branch
open scoped TensorProduct
variable {T : Type} [CommRing T] [Algebra K T]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S} {u : S →ₐ[K] K}

variable {t : T} {a : T →ₐ[K] A}

theorem InverseAt.lift (P : InverseAt h t) (ha : IsUnit (a t)) :
    ∃! b : S →ₐ[K] A, b.comp h = a := by
  choose x hx using P.onto
  let c (s : S) := (↑(ha.unit⁻¹) : A) * a (x s)
  have he {p q : T} (h₀ : h p = h q) : a p = a q := by
    apply ha.mul_left_cancel
    rw [← map_mul,← map_mul,P.eq p q h₀]
  have hc (s : S) : a t * c s = a (x s) := by
    dsimp only [c]
    rw [← mul_assoc,ha.mul_val_inv,one_mul]
  have hl (p : T) : c (h p) = a p := by
    apply ha.mul_left_cancel
    rw [hc,← map_mul]
    exact he (by rw [hx,map_mul])
  let b : S →ₐ[K] A := {
    toFun := c
    map_zero' := by simpa only [map_zero] using hl 0
    map_one' := by simpa only [map_one] using hl 1
    map_add' := by
      intro w s
      apply ha.mul_left_cancel
      rw [mul_add,hc,hc,hc,← map_add]
      exact he (by rw [map_add,hx,hx,hx,mul_add])
    map_mul' := by
      intro w s
      apply (ha.mul ha).mul_left_cancel
      rw [mul_assoc,hc,mul_mul_mul_comm (a t) (a t),hc,hc,← map_mul,← map_mul]
      exact he (by rw [map_mul,map_mul,hx,hx,hx]; ac_rfl)
    commutes' := fun r => by
      rw [← h.commutes,hl,a.commutes] }
  refine ⟨b,AlgHom.ext hl,fun d hd => ?_⟩
  apply AlgHom.ext
  intro s
  apply ha.mul_left_cancel
  change a t * d s = a t * c s
  rw [hc,← hd,AlgHom.comp_apply,AlgHom.comp_apply,hx,map_mul]

theorem InverseAt.jet (P : InverseAt h t) (hu : u (h t) ≠ 0) : JetAt h u := by
  intro D _ _ z hz a ha
  have ht : z (a t) ≠ 0 := by rw [show z (a t) = u (h t) from DFunLike.congr_fun ha t]; exact hu
  obtain ⟨b,hb,hb'⟩ := P.lift (unit_from_residue hz ht)
  refine ⟨b,⟨?_,hb⟩,fun c hc => hb' _ hc.2⟩
  obtain ⟨_,_,he⟩ := P.lift (a := u.comp h) (isUnit_iff_ne_zero.mpr hu)
  exact (he (z.comp b) (by dsimp only; rw [AlgHom.comp_assoc,hb,ha])).trans (he _ rfl).symm

theorem jet_open [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K R]
    [Algebra.FiniteType K S] (hf : JetAt f u) :
    ∃ t : S, u t = 1 ∧ ∀ v : S →ₐ[K] K, v t ≠ 0 → JetAt f v := by
  let := u.toRingHom.domain_nontrivial
  let := f.toRingHom.domain_nontrivial
  obtain ⟨T,_,_,_,i,j,h,P⟩ := frob_square f
  obtain ⟨t,ht,hi⟩ := P.near hf
  exact ⟨h t,ht,fun _ hv => P.reverse (hi.jet hv)⟩


end PhaseTwo.Rep
