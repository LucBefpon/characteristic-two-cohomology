import CharTwo.FamilyExtended

/-!
# Specialization at zero

The quotient of the extended Rees algebra by t is the associated graded
ring with its original nonnegative grading. This identification records
the value of the specialization on each individual Laurent coefficient.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
  (W : ℕ → Ideal R) [Filtration W]


def fiberPieces : OnPieces W (filtration K W).Gr where
  val q x hx := (filtration K W).proj (liftTerm K W q x hx)
  add _ _ _ ha hb := by rw [liftTerm_add K W ha hb,map_add]
  kill q x hx hy := ((filtration K W).proj_zero_iff _).mpr ((liftTerm_dvd K W q x hx).mpr hy)

def toFiber : Gr W →ₐ[K] (filtration K W).Gr where
  __ := ringOfTerms (fiberPieces K W).lift (by
    rw [← term_one W (mem_zero W _),OnPieces.lift_term]
    change (filtration K W).proj (mon K W 0 1 _) = 1
    rw [mon_one,map_one]) (by
      intro i j x y hx hy
      rw [term_mul,OnPieces.lift_term,OnPieces.lift_term,OnPieces.lift_term]
      exact (congrArg (filtration K W).proj (liftTerm_mul K W hx hy).symm).trans (map_mul _ _ _))
  commutes' c := by
    change (fiberPieces K W).lift (algebraMap K (Gr W) c) = _
    rw [gr_algebraMap,OnPieces.lift_term]
    change (filtration K W).proj (mon K W 0 (algebraMap K R c) _) = _
    rw [mon_scalar,AlgHom.commutes]

theorem toFiber_term {q : ℕ} {x : R} (hx : x ∈ W q) :
    toFiber K W (term W q x hx) = (filtration K W).proj (liftTerm K W q x hx) :=
  (fiberPieces K W).lift_term q x hx

theorem toFiber_proj (q : ℕ) (z : Gr W) :
    toFiber K W (proj W q z) = (filtration K W).component (-(q : ℤ)) (toFiber K W z) := by
  induction z using gr_induction W with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hom n x hx =>
    rw [proj_term]
    split
    next h =>
      subst n
      rw [toFiber_term]
      exact ((filtration K W).component_term _ ⟨x,by
        change x ∈ W (-(-(q : ℤ))).toNat
        simpa only [neg_neg,Int.toNat_natCast]⟩).symm
    next h =>
      rw [map_zero,toFiber_term]
      exact ((filtration K W).component_other (by omega : -(q : ℤ) ≠ -(n : ℤ)) ⟨x,by
        change x ∈ W (-(-(n : ℤ))).toNat
        simpa only [neg_neg,Int.toNat_natCast]⟩).symm

theorem toFiber_injective : Function.Injective (toFiber K W) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply gr_ext_zero W
  intro q
  have ht := toFiber_proj K W q z
  rw [hz,map_zero] at ht
  obtain ⟨p,rfl⟩ := grMk_surjective W z
  rw [proj_grMk,toFiber_term,Increasing.proj_zero_iff,liftTerm_dvd] at ht
  rw [proj_grMk,term_eq_zero_iff]
  exact ht

theorem toFiber_surjective : Function.Surjective (toFiber K W) := by
  intro z
  induction z using (filtration K W).induction with
  | zero => exact ⟨0,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add _ x y⟩
  | hom i x =>
    by_cases h : 0 < i
    · refine ⟨0,(map_zero _).trans (((filtration K W).term_zero_iff x).mpr ?_).symm⟩
      change x.val ∈ W (-(i-1)).toNat
      rw [show (-(i-1)).toNat = 0 by omega]
      exact mem_zero W _
    · have hx : x.val ∈ W (-i).toNat := x.prop
      refine ⟨term W (-i).toNat x.val hx, (toFiber_term K W hx).trans ?_⟩
      refine congrArg (filtration K W).proj ?_
      exact mon_congr K W (i := -((-i).toNat : ℤ)) (j := i)
        (x := x.val) (y := x.val) (hy := hx) (by omega) rfl

def fiberEquiv : Gr W ≃ₐ[K] (filtration K W).Gr :=
  AlgEquiv.ofBijective (toFiber K W) ⟨toFiber_injective K W,toFiber_surjective K W⟩

def special : Rees K W →ₐ[K] Gr W :=
  (fiberEquiv K W).symm.toAlgHom.comp (filtration K W).proj

theorem special_lift {q : ℕ} {x : R} (hx : x ∈ W q) :
    special K W (liftTerm K W q x hx) = term W q x hx := by
  change (fiberEquiv K W).symm ((filtration K W).proj _) = _
  rw [← toFiber_term]
  exact (fiberEquiv K W).symm_apply_apply _

theorem special_zero (a : Rees K W) : special K W a = 0 ↔ t K W ∣ a :=
  (map_eq_zero_iff (fiberEquiv K W).symm (fiberEquiv K W).symm.injective).trans
    ((filtration K W).proj_zero_iff a)

theorem special_surjective : Function.Surjective (special K W) :=
  (fiberEquiv K W).symm.surjective.comp (filtration K W).proj_surjective

end
end CharTwo.Family
