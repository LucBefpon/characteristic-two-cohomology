import SpinCliffordLabels
import SpringerDifferenceTorus

/-!
# A scheme image containing the scalar kernel

The conclusion uses the actual difference map and the actual kernel
equations. No choice of square roots in a test algebra is needed.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open Clifford SpringerDifferenceTorus
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R]
  {G : AffineGroup K A} {F : G.Flag} {H : AffineGroup K B}
  {n : ℕ} {alt : Bool}

theorem eval_cochar {m : ℕ} (a y : Lattice m) (u : Rˣ) :
    ringCharacter a (fun i => u ^ y i) = u ^ pair a y := by
  unfold ringCharacter Lattice.pair
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,← zpow_mul,mul_comm (y i),zpow_add]

theorem negative (w : F.P ≃ₗ[ℤ] F.P) (y : F.Y)
    (h : ∀ a, pair (w a) y = -pair a y) (u : Rˣ) :
    (fun i => u ^ y i) ∈ oneSubWTorusScheme w R := by
  intro a ha
  have e := h a
  rw [(mem_fixedLattice w a).mp ha] at e
  rw [eval_cochar,show pair a y = 0 by omega,zpow_zero]

variable [IsAlgClosed K]

/-- Both ideal and functor-of-points versions, with the same torus and label. -/
theorem minus_eq_iff (p : G.Hom H) (w : F.P ≃ₗ[ℤ] F.P) :
    (∀ (S : Type) [CommRing S] [Algebra K S], minus p F w S = (p.point (R := S)).ker) ↔
    RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤ (SchemeKernel.equations p).ideal := by
  constructor
  · intro h
    exact sup_eq_left.mp (SpringerDifferenceTorus.ideal p w (SchemeKernel.equations p)
      (fun S _ _ => (h S).symm)).symm
  intro h S _ _
  apply Subgroup.ext
  intro z
  rw [SpringerDifferenceTorus.intersection,sup_eq_left.mpr h,← (SchemeKernel.equations p).test]
  rfl

variable [CharP K 2] {π : G.Hom (special K n alt)}

/-- A cocharacter which is negated and restricts to the marked axis suffices. -/
theorem of_cocharacter (a : Axis π) (w : F.P ≃ₗ[ℤ] F.P) (y : F.Y)
    (neg : ∀ b, pair (w b) y = -pair b y)
    (mark : ∀ (S : Type) [CommRing S] [Algebra K S] (u : Sˣ) (hu : u.val^2 = 1),
      F.T.splitMap.hom S (fun i => u ^ y i) = a.point u.val hu) :
    RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤ (SchemeKernel.equations π).ideal := by
  apply (minus_eq_iff π w).mp
  intro S _ _
  apply Subgroup.ext
  intro z
  rw [minus_iff,MonoidHom.mem_ker]
  refine ⟨And.left,fun hz => ⟨hz,?_⟩⟩
  obtain ⟨s,hs,hz'⟩ := (a.kernel z).mp hz
  have he : s*s = 1 := (sq s).symm.trans hs
  let u : Sˣ := ⟨s,s,he,he⟩
  exact ⟨_,negative w y neg u,(mark S u hs).trans hz'⟩

omit [IsAlgClosed K] in
theorem ground_injective (a : Axis π) : Function.Injective (π.point (R := K)) := by
  intro b c e
  obtain ⟨s,hs,he⟩ := (a.kernel (b*c⁻¹)).mp (by rw [map_mul,map_inv,e,mul_inv_cancel])
  have h : s = 1 := frobenius_inj K 2 (hs.trans (one_pow _).symm)
  subst s
  exact mul_inv_eq_one.mp (he.symm.trans (a.one K))

/-- Two projected identities over K force the *whole* line to lie in the
scheme image. The square root occurs only in the algebraically closed field. -/
theorem line_ideal (a : Axis π) (w : F.P ≃ₗ[ℤ] F.P) (c : G.SplitMap 1)
    (h : ∀ s : Kˣ, ∃ b, π.point (F.T.τ b) = π.point (c.hom K (fun _ => s)) ∧
      π.point (F.T.τ (torusAct w.toLinearMap b)) = (π.point (c.hom K (fun _ => s)))⁻¹) :
    RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤ RingHom.ker c.pull.toRingHom := by
  intro f hf
  change c.pull f = 0
  apply SplitMap.laurent_ext
  intro t
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t 0).val (by decide : 0 < 2)
  have hn : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0)] at hz
    exact (t 0).ne_zero hz.symm
  let s := Units.mk0 z hn
  have ht : t = (fun _ : Fin 1 => s) ^ 2 := by
    funext i
    rw [Fin.eq_zero i]
    apply Units.ext
    change (t 0).val = (s ^ 2).val
    rw [Units.val_pow_eq_pow_val]
    exact hz.symm
  obtain ⟨b,hb,hw⟩ := h s
  have e : c.hom K t = (SpringerDifferenceTorus.difference w).hom K b := by
    apply ground_injective a
    rw [ht,map_pow,map_pow,SpringerDifferenceTorus.difference_apply,F.T.splitMap_ground,
      map_mul F.T.τ,map_inv F.T.τ,map_mul,map_inv,hb]
    change _ = _ * (π.point (F.T.τ (torusAct w.toLinearMap b)))⁻¹
    rw [hw,inv_inv,sq]
  rw [← c.hom_eval,e,SplitMap.hom_eval,show (SpringerDifferenceTorus.difference w).pull f = 0 from hf,map_zero,map_zero]

omit [IsAlgClosed K] in
/-- Specialize a marked line to the universal kernel point. This application
of the axis test needs no density of the field points of the kernel. -/
theorem axis_ideal (a : Axis π) (c : G.SplitMap 1)
    (mark : ∀ (S : Type) [CommRing S] [Algebra K S] (u : Sˣ) (hu : u.val^2 = 1),
      c.hom S (fun _ => u) = a.point u.val hu) :
    RingHom.ker c.pull.toRingHom ≤ (SchemeKernel.equations π).ideal := by
  let U := SchemeKernel.equations π
  let x : G.Point U.Coord := ⟨U.π⟩
  have hx : π.point x = 1 := U.universal
  obtain ⟨r,hr,he⟩ := (a.kernel x).mp hx
  have hr' : r*r = 1 := (sq r).symm.trans hr
  let s : U.Coordˣ := ⟨r,r,hr',hr'⟩
  have h : c.hom U.Coord (fun _ => s) = x := (mark U.Coord s hr).trans he
  intro f hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change x.eval f = 0
  rw [← h,c.hom_eval,show c.pull f = 0 from hf,map_zero]

#print axioms negative
#print axioms minus_eq_iff
#print axioms of_cocharacter
#print axioms ground_injective
#print axioms line_ideal
#print axioms axis_ideal
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
