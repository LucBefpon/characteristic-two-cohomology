import EveCartierSymbol
import PhaseTwo.ManuscriptVolumeAtlas
import PhaseTwo.ManuscriptEmbeddingField
import CharTwo.DegreeFrobenius

/-!
# The coordinate formula for the trace on the function field

The output of Frames.localTrace lives in the square subfield, inside E.
The Frobenius-linear trace takes its unique square root. Multiplication by
J converts the invariant volume to the coordinate volume.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Vertex.FRegular CanonicalOrbit.Commutator
open PhaseTwo.ManuscriptVolume PhaseTwo.ManuscriptEmbedding
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

variable {E R : Type} [Field E] [CharP E 2] {D : E →+ E} {n : ℕ}

abbrev squares (E : Type) [Field E] [CharP E 2] := (frobenius E 2).fieldRange

theorem square_rank (E : Type) [Field E] [CharP E 2] :
    Module.finrank (squares E) E = Degree.rank (frobenius E 2) := by
  let i := (frobenius E 2).codRestrict (squares E) (fun x => ⟨x,rfl⟩)
  have hi : Function.Bijective i := by
    refine ⟨i.injective,fun a => ?_⟩
    obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp a.property
    exact ⟨x,Subtype.ext hx⟩
  have h : Degree.rank i * Degree.rank (squares E).subtype = Degree.rank (frobenius E 2) :=
    Degree.rank_comp i (squares E).subtype
  rw [(Degree.rank_one i).mpr hi,one_mul] at h
  exact h

private theorem square_scalar {T : E →+ E} (h : OverSquares T) (a : squares E) (z : E) :
    T (algebraMap (squares E) E a * z) = algebraMap (squares E) E a * T z := by
  obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp a.property
  change x^2 = algebraMap (squares E) E a at hx
  rw [← hx,h]

/-- The released Jacobian construction applies over the square subfield. -/
theorem square_jacobian (hD : FLinear 1 D) (h : Order (squared D) n) :
    Jacobian (squares E) (symbol (squared D) n) := by
  let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a=b)
  have hs := squared_linear hD
  constructor
  · intro x i a b
    rw [slot,slot,slot,delta_apply,delta_apply,delta_apply,add_mul,map_add,add_mul]
    abel
  · exact h.leibniz
  · intro x i a
    rw [slot,delta_apply,square_scalar (hs.iter' _),sub_self]
  intro x i j hij
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩
  rw [slot,take_slot _ _ hj,(hs.iter' _).twice]
  rfl

theorem field_frames (hD : FLinear 1 D) (h : Order (squared D) n)
    (hr : Degree.rank (frobenius E 2) = 2^n) :
    Nonempty (Frames (squares E) E (symbol (squared D) n)) := by
  apply (square_jacobian hD h).frames
  rw [square_rank,Fintype.card_fin,hr]

/-- On every nondegenerate coordinate tuple, the same squared operator
agrees with the released top coefficient functional on *all* fractions. -/
theorem field_trace (hD : FLinear 1 D) (f : Frames (squares E) E (symbol (squared D) n))
    (x : Fin n → E) (hx : symbol (squared D) n x ≠ 0) (y : E) :
    f.localTrace x y = (D y)^2 := by
  let J := symbol (squared D) n x
  let u : E →ₗ[squares E] E :=
    { toFun := squared D
      map_add' := map_add _
      map_smul' := fun a z => square_scalar (squared_linear hD) a z }
  let m := LinearMap.mul (squares E) E J
  have he : (f.localTrace x).comp m = u.comp m := by
    apply (f.chart x hx).test f.size
    intro I
    let a := mono (algebraMap E E ∘ x) I
    change top (f.deriv x) (J * (J * a)) = (D (J * a))^2
    have linear : top (f.deriv x) (J^2 * a) = J^2 * top (f.deriv x) a :=
      map_smul (top (f.deriv x)) (⟨J^2,⟨J,rfl⟩⟩ : squares E) a
    have c := coefficient hD x I 1
    rw [one_pow,one_mul,one_mul] at c
    change D (J * a) = if I = Finset.univ then J else 0 at c
    rw [← mul_assoc,← sq,linear,c,show top (f.deriv x) a = _ from (f.chart x hx).top_mono I]
    by_cases hI : I = Finset.univ <;> simp [hI]
  have hy : f.localTrace x (J * (y/J)) = (D (J * (y/J)))^2 :=
    DFunLike.congr_fun he (y/J)
  rwa [mul_div_cancel₀ _ (show J ≠ 0 from hx)] at hy

section Fraction
variable [CommRing R] [CharP R 2] [Algebra R E] {C : R →+ R}

theorem iter_base (hD : Extension C D) (l : List R) (a : R) :
    iter (squared D) (l.map (algebraMap R E)) (algebraMap R E a) =
      algebraMap R E (iter (squared C) l a) := by
  induction l generalizing a with
  | nil =>
    change (D (algebraMap R E a))^2 = algebraMap R E ((C a)^2)
    rw [hD.base,map_pow]
  | cons x l ih =>
    rw [List.map_cons,iter_cons,iter_cons,delta_apply,delta_apply,← map_mul,ih,ih,
      map_sub,map_mul (algebraMap R E) x]

theorem symbol_base (hD : Extension C D) (x : Fin n → R) :
    symbol (squared D) n (algebraMap R E ∘ x) = algebraMap R E (symbol (squared C) n x) := by
  have h := iter_base hD (dirs Finset.univ x) 1
  rw [map_one,dirs,List.map_map] at h
  exact h

variable [IsDomain R] [IsFractionRing R E]

omit [CharP R 2] [CharP E 2] in
private theorem integral_tests (R : Type) [CommRing R] [IsDomain R] [Algebra R E]
    [IsFractionRing R E] {T : E →+ E} (hT : OverSquares T) (l : List E)
    (hz : ∀ r : List R, r.length = l.length → iter T (r.map (algebraMap R E)) = 0) :
    iter T l = 0 := by
  induction l generalizing T with
  | nil => exact hz [] rfl
  | cons x l ih =>
    obtain ⟨a,b,hb,he⟩ := Jacobson.clear_square R x
    have ha : delta (algebraMap R E a) (iter T l) = 0 := by
      rw [← iter_delta]
      apply ih (hT.delta' _)
      intro r hr
      rw [iter_delta]
      exact hz (a::r) (by rw [List.length_cons,hr,List.length_cons])
    rw [iter_cons,delta_eq_zero]
    intro z
    apply mul_left_cancel₀ (Jacobson.denominator_ne_zero E hb)
    rw [map_pow,← (hT.iter' l) (algebraMap R E b),← mul_assoc,← map_pow,mul_comm _ x,
      he,delta_eq_zero.mp ha,← mul_assoc,mul_comm _ x,he]

theorem field_order (hD : Extension C D) (h : Order (squared C) n) : Order (squared D) n := by
  intro l hl
  apply integral_tests R (squared_linear hD.linear)
  intro r hr
  ext x
  obtain ⟨a,b,hb,he⟩ := Jacobson.clear_square R x
  apply mul_left_cancel₀ (Jacobson.denominator_ne_zero E hb)
  rw [AddMonoidHom.zero_apply,mul_zero,map_pow,← (squared_linear hD.linear).iter' _ (algebraMap R E b),
    ← map_pow,mul_comm _ x,he,iter_base hD,h r (hr.symm ▸ hl),AddMonoidHom.zero_apply,map_zero]

end Fraction
#print axioms field_frames
#print axioms field_order
#print axioms symbol_base
#print axioms field_trace
end EveCartier
end
