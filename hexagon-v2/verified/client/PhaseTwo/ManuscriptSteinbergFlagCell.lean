import PhaseTwo.ManuscriptSteinbergNegative

/-! # The two halves have a common translate in every direction -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

theorem upper_le [Infinite K] (g : Geometry d) :
    upper d ≤ (F.T.rising d.twiceRho).toSubmonoid := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨a,ha,q,t,rfl⟩
  exact contracted q (g.support.positive _ ha) t

theorem lower_le [Infinite K] (g : Geometry d) :
    BigCell.lower d ≤ (F.T.rising (-d.twiceRho)).toSubmonoid := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨a,ha,q,t,rfl⟩
  have hp := g.support.positive a ha
  apply contracted q _ t
  rwa [Torus.reverse_pair,neg_pair,neg_neg]

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem meet (hc : G.GeometricallyConnected) (g : Geometry d) (b : G.Point K) :
    ∃ x ∈ F.T.cell d.twiceRho, ∃ y ∈ F.T.cell d.twiceRho, x = b*y := by
  apply (F.T.cell_parametrized _).translate (B := ⊤) (hc K) _ (Subgroup.mem_top _)
  intro a
  refine ⟨fun ha x _ => ?_,fun ha x _ => ha x (Subgroup.mem_top _)⟩
  have hz : G.σ a = 0 := by
    apply BigCell.dense g
    intro u hu t v hv
    rw [← Point.inv_eval,mul_inv_rev,mul_inv_rev]
    apply ha
    exact ⟨_,(F.T.half d.twiceRho).inv_mem (F.T.rising_half _ (upper_le g hv)),_,
      (F.T.half (-d.twiceRho)).mul_mem
        ((F.T.half _).inv_mem (F.T.torus_half _ ⟨t,rfl⟩))
        ((F.T.half _).inv_mem (F.T.rising_half _ (lower_le g hu))),rfl⟩
  rw [← inv_inv x,Point.inv_eval,hz,map_zero]

theorem stabilizer (hc : G.GeometricallyConnected) (g : Geometry d)
    (h : LineOrbit π D) {x : M} (hx : x ∈ D) (hn : x ≠ 0)
    (hH : F.T.half d.twiceRho ≤ Projective.line π x) :
    Projective.line π x = F.T.half d.twiceRho := by
  refine le_antisymm (fun b hb => ?_) hH
  let U := F.T.half d.twiceRho
  let V := F.T.half (-d.twiceRho)
  let Z := Projective.line π x
  obtain ⟨_,⟨p,hp,q,hq,rfl⟩,_,⟨s,hs,t,ht,rfl⟩,he⟩ := meet hc g b
  dsimp only at he
  have heq : p⁻¹*b*s = q*t⁻¹ := by
    rw [mul_assoc,← mul_left_inj t,inv_mul_cancel_right,mul_assoc,mul_assoc,← he,
      inv_mul_cancel_left]
  have hm : p⁻¹*b*s ∈ Z := Z.mul_mem (Z.mul_mem (Z.inv_mem (hH hp)) hb) (hH hs)
  have hv : p⁻¹*b*s ∈ V := by rw [heq]; exact V.mul_mem hq (V.inv_mem ht)
  have hu : p⁻¹*b*s ∈ U := by
    obtain ⟨a,ha,u,hu,e⟩ := F.T.half_mem.mp hv
    rw [← e] at hm ⊢
    have h' := F.T.torus_half d.twiceRho ha
    rw [negative g h hx hn hH ((Z.mul_mem_cancel_left (hH h')).mp hm) hu,mul_one]
    exact h'
  exact (U.mul_mem_cancel_left (U.inv_mem hp)).mp ((U.mul_mem_cancel_right hs).mp hu)


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
