import RealizationEmbedded
import RealizationCurves

/-! # The simple exponentials are additive polynomial curves in the affine group -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.Lattice Polynomial Point
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] {Y : Module.End L M}

theorem conjugate_pow (u : (Module.End L M)ˣ) (n : ℕ) :
    conj u (Y^n) = (conj u Y)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,conj_apply,mul_one,Units.mul_inv]
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih,conj_apply u Y,← mul_assoc,← mul_assoc,
      Operators.mul_conj,mul_assoc u.val (Y^n) Y,conj_apply]

theorem conjugate_nil (u : (Module.End L M)ˣ) (h : IsNilpotent Y) : IsNilpotent (conj u Y) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [← conjugate_pow,hn,map_zero]⟩

theorem conjugate_exp (u : (Module.End L M)ˣ) (h : IsNilpotent Y) (t : L) :
    conj u (expAt t Y) = expAt t (conj u Y) := by
  obtain ⟨n,hn⟩ := h
  have hh : (conj u Y)^n = 0 := by rw [← conjugate_pow,hn,map_zero]
  rw [expAt_eq hn,expAt_eq hh,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,conjugate_pow]

theorem exp_regular (h : IsNilpotent Y) (f : Module.Dual L (Module.End L M)) :
    ∃ p : L[X], (∀ t, p.eval t = f (expAt t Y)) ∧ p.coeff 1 = f Y := by
  obtain ⟨n,hn⟩ := h
  have hk := pow_eq_zero_of_le (Nat.le_add_right n 2) hn
  refine ⟨∑ i ∈ Finset.range (n+2), Polynomial.monomial i (f (Y^i) / (i.factorial : L)),?_,?_⟩
  · intro t
    rw [expAt_eq hk,eval_finsetSum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_monomial,map_smul,smul_eq_mul,div_eq_mul_inv,div_eq_mul_inv]
      ring
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [coeff_monomial,Finsupp.single_eq_same,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
  intro i _ h
  rw [coeff_monomial,Finsupp.single_eq_of_ne h.symm]

namespace MatrixHull
variable [Module.Finite L M] [CharZero L] {U : Subgroup (Module.End L M)ˣ}
  (h : IsNilpotent Y) (hm : ∀ t : L, flow h t ∈ U)

def curve (t : L) : (group U).Point L := point U ⟨_,hm t⟩

theorem on_curve (t : L) : onPoints U (curve h hm t) = flow h t := on_point U _

theorem curve_zero : curve h hm 0 = 1 := by
  apply faithful U
  rw [on_curve,flow_zero,map_one]

theorem curve_add (x y : L) : curve h hm (x+y) = curve h hm x * curve h hm y := by
  apply faithful U
  rw [on_curve,map_mul,on_curve,on_curve,flow_add]

theorem curve_reg (a : Coord U) : ∃ p : L[X], ∀ t, p.eval t = (curve h hm t).eval a := by
  induction a using entry_induction U with
  | gen s f =>
    obtain ⟨p,hp,_⟩ := exp_regular h f
    cases s with
    | true => exact ⟨p,fun t => by rw [entry_eval,on_curve];exact hp _⟩
    | false =>
      refine ⟨p.comp (-X),fun t => ?_⟩
      rw [eval_comp,eval_neg,eval_X,hp,entry_inv,on_curve,← flow_neg];rfl
  | scalar c => exact ⟨C c,fun _ => by
      rw [eval_C,AlgHom.commutes,Algebra.algebraMap_self_apply]⟩
  | add _ _ hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact ⟨p+q,fun _ => by rw [eval_add,hp,hq,map_add]⟩
  | mul _ _ hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact ⟨p*q,fun _ => by rw [eval_mul,hp,hq,map_mul]⟩

theorem curve_path :
    ∃ (P : (group U).Point L[X]) (v : (group U).lie), (∀ t, specializeAt t P = curve h hm t) ∧
      (∀ a, (P.eval a).coeff 1 = v.val.lin a) ∧ tangent U v = Y := by
  obtain ⟨P,hP⟩ := polynomialPoint _ (curve_reg h hm)
  have h0 : specializeAt 0 P = 1 := (hP _).trans (curve_zero _ _)
  have hf : Flag.Path.Flat P 1 := fun _ _ h k => by omega
  refine ⟨P,jet h0 (by decide : 0 < 1) hf,hP,fun _ => rfl,?_⟩
  apply Representation.dual_ext (K := L)
  intro f
  obtain ⟨p,hp,he⟩ := exp_regular h f
  have eq : P.eval (entry U true f) = p := by
    apply Polynomial.funext
    intro t
    rw [← specializeAt_eval,hP,entry_eval,on_curve,hp];rfl
  rw [tangent_apply,jet_apply,eq,he]

end MatrixHull

namespace Operators
open MatrixHull
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} [CharZero L] [Module.Finite L M]
  (S : Operators d L M) {a η : F.P} (h : IsNilpotent Y) (hm : ∀ t : L, flow h t ∈ S.group)

theorem curve_scales (hw : S.Shift a Y) (t : TorusPoints L F.rank) (x : L) :
    S.T.τ t * curve h hm x * (S.T.τ t)⁻¹ = curve h hm ((character a t : L)*x) := by
  apply faithful S.group
  rw [map_mul,map_mul,map_inv,S.on_T,on_curve,on_curve]
  apply Units.ext
  change (S.torus t).val * expAt x Y * (S.torus t)⁻¹.val = expAt _ _
  rw [← conj_apply,conjugate_exp _ h,hw.character,expAt,expAt,smul_smul,mul_comm]

theorem curve_rising (hw : S.Shift a Y) (hh : 0 < Lattice.pair a η) :
    (∀ x, curve h hm x ∈ S.T.rising η) ∧
    ∃ v ∈ subgroupLie (S.T.rising η), tangent S.group v = Y := by
  obtain ⟨P,v,hP,hv,he⟩ := curve_path h hm
  let p : S.T.WeightPath a v :=
    ⟨P,⟨by rw [hP,curve_zero],fun t x => by rw [hP,hP,S.curve_scales h hm hw]⟩,hv⟩
  exact ⟨fun x => (hP x) ▸ p.rising hh x,v,p.inside (p.rising hh),he⟩

#print axioms curve_path
#print axioms curve_rising
end Operators
end PhaseTwo.Manuscript.Forms.Construction
