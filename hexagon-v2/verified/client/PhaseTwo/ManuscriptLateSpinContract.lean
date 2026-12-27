import PhaseTwo.ManuscriptLateSpinOrbit

/-! # Corollary 12.4, detecting divisibility on the symplectic group

On the twisted frame the coordinates are the principal minors of the
ordinary or alternating orbit matrix. The stationary normalization
contains their image and has all fourth powers in it. A regular quotient
on the group therefore descends by normality of the rank locus.
-/
namespace PhaseTwo.ManuscriptLate.Spin
open SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite
variable [CharP K 2] [IsAlgClosed K]
attribute [local instance] coord_dom coord_char
open CharTwo.AffineGroup CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep
open MvPolynomial (X)

omit [CharP K 2] [IsAlgClosed K] in
theorem principal_squares [CharP R 2] [Algebra K R] {Z : Mat n R} (hs : Z.transpose = Z)
    (z : MatPoly (Letter n) K) :
    (evalMatrix Z z)^2 ∈ ((evalMatrix Z).comp (principal K n)).range := by
  rw [principal_eval]
  induction z using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,← map_pow]
    exact Subalgebra.algebraMap_mem _ _
  | add x y hx hy =>
    rw [map_add,CharTwo.add_sq]
    exact add_mem hx hy
  | mul_X x i hx =>
    rw [map_mul,mul_pow]
    apply mul_mem hx
    obtain ⟨i,j⟩ := i
    refine ⟨kato (spGenP K n) (spGenV K n) i j,?_⟩
    have he := kato_map (spGenP K n) (spGenV K n)
      (evaluation K (pointP Z) Z.diag).toRingHom
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Pf.eval_p (Pf.point_alt hs),
      Pf.eval_v,kato_frame] at he
    rw [evalMatrix_X]
    exact congrArg (fun M => M i j) he

theorem stationary_range (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (n r : ℕ) (alt : Bool) :
    ∃ x : Null (Sp.group K n),
      (twisted K n r alt).range ≤ orbit_normal (Sp.reductive K n) x ∧
      ∀ z : orbit_normal (Sp.reductive K n) x, z.val^4 ∈ (twisted K n r alt).range := by
  obtain ⟨x,hx,Z,hz,hs⟩ := orbit_choice K n r alt
  let red := Sp.reductive K n
  refine ⟨x,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ a
    change test (generic K n) r alt z ∈ _
    rw [hx,AlgHom.comp_apply,← orbit_val]
    exact Subtype.property _
  intro z
  obtain ⟨b,hb⟩ := (group_normalization red x).squares z
  obtain ⟨t,rfl⟩ := Sp.orbitMap_onto x b
  have h : Sp.orbitPull x t = z.val^2 :=
    (orbit_val x t).symm.trans (congrArg Subtype.val hb)
  obtain ⟨u,hu⟩ := principal_squares (K := K) hs t
  refine ⟨proj K n r alt u,?_⟩
  change test (generic K n) r alt u = _
  rw [hx,← show 2*2 = 4 from rfl,pow_mul,← h,hz]
  exact hu

theorem twisted_contract {a b : Locus K n r alt}
    (h : twisted K n r alt b ∣ twisted K n r alt a) : b ∣ a := by
  let f := twisted K n r alt
  have hi := twisted_injective K n r alt
  let := Function.Injective.isDomain f hi
  let := (singularities K n r alt).1
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_dvd_iff,map_eq_zero_iff _ hi] at h
    rw [h]
    exact dvd_zero _
  obtain ⟨x,hx,hs⟩ := stationary_range K n r alt
  obtain ⟨z,hz⟩ := h
  let N := orbit_normal (Sp.reductive K n) x
  have hm (u) : f u ∈ N := hx ⟨u,rfl⟩
  have hn : z ∈ N := NormalField.cancel_stationary z (x := ⟨_,hm b⟩) (y := ⟨_,hm a⟩)
    (fun he => hb ((map_eq_zero_iff _ hi).mp (congrArg Subtype.val he))) ((mul_comm _ _).trans hz.symm)
  obtain ⟨c,hc⟩ := hs ⟨z,hn⟩
  change f c = z^4 at hc
  apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 4 ≠ 0)).mp
  exact ⟨c,hi (by rw [map_pow,map_mul,map_pow,hc,hz,mul_pow])⟩

theorem contract {a b : Locus K n r alt}
    (h : pull K n r alt b ∣ pull K n r alt a) : b ∣ a := by
  apply twisted_contract
  rw [← twist_pull,← twist_pull]
  exact map_dvd (twist K n) h

end
end PhaseTwo.ManuscriptLate.Spin
