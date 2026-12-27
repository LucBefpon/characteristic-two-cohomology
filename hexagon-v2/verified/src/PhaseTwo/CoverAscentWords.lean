import PhaseTwo.DerivedCoverSemisimple
import PhaseTwo.CoverCommutator

/-!
# Coroot words in the abstract commutator subgroup

The rank-one identities can be evaluated over the Laurent algebra
by interpolation at points. A nontrivial toral eigenvalue realizes
each root parameter as a commutator before any change of scalars.
-/
namespace PhaseTwo.CoverAscent
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.DerivedCover
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}

theorem map_mem {P Q : Type} [Group P] [Group Q] (f : P →* Q) {x : P}
    (hx : x ∈ _root_.commutator P) : f x ∈ _root_.commutator Q := by
  have h : (_root_.commutator P).map f ≤ _root_.commutator Q := by
    rw [map_commutator_eq]
    exact Subgroup.commutator_mono le_top le_top
  exact h ⟨x,hx,rfl⟩

theorem covers (hπ : CentralIsogeny π) :
    _root_.commutator (G.Point R) ≤ (π.point (R := R)).range := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  exact ⟨CoverCommutator.bracket hπ x y,CoverCommutator.bracket_over hπ x y⟩

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
variable {F : G.Flag} {d : F.Data} {a : F.P}
variable [CharP K 2] [IsAlgClosed K]

open Polynomial

omit [CharP K 2] in
theorem root_member (u : F.Parameter a) {s : TorusPoints K F.rank} (hn : character a s ≠ 1)
    (z : R) : ∃ x ∈ _root_.commutator (G.Point R),
      ∀ f : R →ₐ[K] K, Point.extend f x = u.u (f z) := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hn (character_zero s)
  obtain ⟨v,hv⟩ := parameter_curve u ha
  let c := (character a s : K) - 1
  have hc : c ≠ 0 := sub_ne_zero.mpr fun h => hn (Units.ext h)
  let p := Point.extend (aeval (z * algebraMap K R c⁻¹)) ((Hull.incl _).point v)
  refine ⟨⁅base R (F.T.τ s),p⁆,Subgroup.commutator_mem_commutator
    (Subgroup.mem_top _) (Subgroup.mem_top _),fun f => ?_⟩
  let t := f z / c
  have h : Point.extend f p = u.u t := by
    change (Hull.incl _).point (Point.extend (f.comp (aeval (z * algebraMap K R c⁻¹))) v) = _
    rw [← aeval_algHom,map_mul,f.commutes,Algebra.algebraMap_self_apply,← div_eq_mul_inv,hv]
  have ht : (u.u t)⁻¹ = u.u (-t) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← u.add,add_neg_cancel,u.zero]
  rw [map_commutatorElement,h,extend_base,commutatorElement_def]
  change F.T.τ s * u.u t * (F.T.τ s)⁻¹ * (u.u t)⁻¹ = _
  rw [u.scales,ht,← u.add,← sub_eq_add_neg,← sub_one_mul]
  change u.u (c * (f z / c)) = _
  rw [mul_div_cancel₀ _ hc]

theorem coroot_member (r : d.Root a) (ha : a ∈ d.roots) (z : Rˣ) :
    ∃ x ∈ _root_.commutator (G.Point R), ∀ f : R →ₐ[K] K,
      Point.extend f x = F.T.τ (cocharacter (d.coroot a) (Units.map f.toRingHom.toMonoidHom z)) := by
  obtain ⟨s,_,hp,hm⟩ := coroot_value r ha
  obtain ⟨P,hP,hp'⟩ := root_member r.plus hp (↑(z⁻¹) : R)
  obtain ⟨M,hM,hm'⟩ := root_member r.minus hm (z : R)
  have hn : r.n ∈ _root_.commutator (G.Point K) := by
    rw [r.representative]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (root_mem r ha _).1 (root_mem r ha _).2)
      (root_mem r ha _).1
  have hN : base R r.n ∈ _root_.commutator (G.Point R) :=
    map_mem (Point.extend (Algebra.ofId K R)) hn
  refine ⟨(P * base R r.n)⁻¹ * M * P⁻¹,Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ hP hN)) hM)
      (Subgroup.inv_mem _ hP),fun f => ?_⟩
  let w := Units.map f.toRingHom.toMonoidHom z
  have h₁ : Point.extend f P = r.plus.u (↑(w⁻¹) : K) := by
    rw [show w⁻¹ = Units.map f.toRingHom.toMonoidHom z⁻¹ from (map_inv _ _).symm]
    exact hp' f
  have h₂ : Point.extend f M = r.minus.u w := hm' f
  have h₃ : Point.extend f (base R r.n) = r.n := (extend_base _ _).trans rfl
  rw [map_mul,map_mul,map_inv,map_mul,map_inv,h₁,h₂,h₃,r.gauss w,
    ← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right]

end
end PhaseTwo.CoverAscent
