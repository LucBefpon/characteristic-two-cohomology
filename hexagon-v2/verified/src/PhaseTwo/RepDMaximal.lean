import PhaseTwo.RepDSimply
import CharTwo.CentralFlags

/-!
# Maximality of the lifted coroot torus
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Derived
open scoped commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 910000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} {Y : AffineGroup K B}
    {ρ : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))}

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B] [CharP K 2] [IsAlgClosed K]

omit [Algebra.FiniteType K B] in
theorem centralizes_sc (red : G.Reductive) (d : F.Data)
    {y : (Hull.scheme (_root_.commutator (G.Point K))).Point K}
    (hc : ∀ z, (Hull.incl _).point y * scTorusMap d K z =
      scTorusMap d K z * (Hull.incl _).point y) :
    (Hull.incl _).point y ∈ (scTorusMap d K).range := by
  let g := (Hull.incl _).point y
  rw [← derived_torus red d]
  refine ⟨⟨y,rfl⟩,fixed_maximal red F.maximal ?_⟩
  intro t
  obtain ⟨x,hx,c,hc',he⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show F.T.τ t ∈ ((Hull.incl (_root_.commutator (G.Point K))).point (R := K)).range ⊔
      Subgroup.center (G.Point K) by rw [derived_center red]; exact Subgroup.mem_top _)
  have hm : x ∈ F.T.τ.range := (F.T.τ.range.mul_mem_cancel_right
    (center_le_torus red F.T F.maximal hc')).mp (he.symm ▸ (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩))
  have hsc : x ∈ (scTorusMap d K).range := by
    rw [← derived_torus red d]
    exact ⟨hx,hm⟩
  obtain ⟨z,rfl⟩ := hsc
  change g * _ = _ * g
  rw [← he,← mul_assoc,hc,mul_assoc,Subgroup.mem_center_iff.mp hc' g,mul_assoc]

theorem maximal_of_lift (red : G.Reductive) (d : F.Data) (redY : Y.Reductive)
    (hρ : CentralIsogeny ρ) (T : Y.Torus (Fintype.card (Node d)))
    (ht : ∀ t, (Hull.incl _).point (ρ.point (T.τ t)) =
      scTorusMap d K (t ∘ Fintype.equivFin (Node d))) : T.Maximal := by
  intro l U hU
  refine le_antisymm ?_ hU
  intro x hx
  obtain ⟨n,hn,hexp⟩ := kernel_exponent redY hρ
  obtain ⟨y,hy,rfl⟩ := U.pow_surjective hn hx
  let e := Fintype.equivFin (Node d)
  have hl (z : Node d → Kˣ) :
      (Hull.incl _).point (ρ.point (T.τ (z ∘ e.symm))) = scTorusMap d K z := by
    rw [ht]
    exact congrArg (scTorusMap d K) (funext fun i => congrArg z (e.symm_apply_apply i))
  have hm : (Hull.incl _).point (ρ.point y) ∈ (scTorusMap d K).range := by
    apply centralizes_sc red d
    intro z
    rw [← hl,← map_mul,← map_mul,← map_mul,← map_mul]
    exact congrArg (fun v => (Hull.incl _).point (ρ.point v))
      (commute_range U hy (hU ⟨_,rfl⟩)).eq
  obtain ⟨z,hz⟩ := hm
  have he : ρ.point (T.τ (z ∘ e.symm)) = ρ.point y := Hull.point_inj _ ((hl z).trans hz)
  have hk := hexp K (y * (T.τ (z ∘ e.symm))⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
  have hc := (commute_range U hy (hU ⟨z ∘ e.symm,rfl⟩)).inv_right
  rw [hc.mul_pow,inv_pow,mul_inv_eq_one] at hk
  rw [hk]
  exact T.τ.range.pow_mem ⟨_,rfl⟩ _

end PhaseTwo.Rep
