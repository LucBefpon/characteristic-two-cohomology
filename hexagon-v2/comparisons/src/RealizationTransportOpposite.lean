import RealizationTransportBorel

/-! # Both chosen opposite Borels are respected

By the longest-element theorem the two conjugations induce precisely
the same automorphism of the original torus. Composing the given map
with these conjugations reduces the opposite Borel to the first.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E)
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data} (e' : Match d E')
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
include red

theorem torus_longest {n : H.Point L} (hn : D.Implements n E.w₀.toLinearMap)
    (t : TorusPoints L F.rank) :
    n⁻¹ * D.T.τ (torusMap e t) * n =
      D.T.τ (torusMap e (pullPoints L d.w₀.toLinearMap t)) := by
  obtain ⟨s,hs,he⟩ := hn (torusMap e t)
  rw [hs]
  apply congrArg D.T.τ
  have h (a : D.P) : character a s =
      character a (torusMap e (pullPoints L d.w₀.toLinearMap t)) := by
    obtain ⟨b,rfl⟩ := e.wt.surjective a
    rw [← he,LinearEquiv.coe_coe,e.longest_eq red (e.targetGeometry red),transported_char,
      transported_char,character_pull];rfl
  funext j
  rw [← character_unit s j,h,character_unit]

variable (f : H.Hom H')
  (hf : ∀ t : TorusPoints L F.rank, f.point (D.T.τ (torusMap e t)) = D'.T.τ (torusMap e' t))
variable [Algebra.FiniteType L C] [IsDomain C]

include hf in
theorem map_minus {x : H.Point L} (hx : x ∈ D.minus) : f.point x ∈ D'.minus := by
  obtain ⟨n,hb,hn⟩ := E.longest
  obtain ⟨m,hc,hm⟩ := E'.longest
  let k := (conjugate m⁻¹).comp (f.comp (conjugate n))
  have hk (y : H.Point L) : k.point y = m * f.point (n⁻¹*y*n) * m⁻¹ := by
    change (conjugate m⁻¹).point (f.point ((conjugate n).point y)) = _
    rw [conjugate_at,conjugate_at,inv_inv]
  have ht (t : TorusPoints L F.rank) :
      k.point (D.T.τ (torusMap e t)) = D'.T.τ (torusMap e' t) := by
    rw [hk,torus_longest e red hn,hf,← torus_longest e' red hm,← mul_assoc,← mul_assoc,
      mul_inv_cancel,one_mul,mul_inv_cancel_right]
  have hp : n*x*n⁻¹ ∈ D.plus := by
    rw [hb,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]
    exact hx
  have he := (hc _).mp (map_plus e e' k ht (e.targetGeometry red) (e'.targetGeometry red) hp)
  rw [hk,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right,
    ← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at he
  exact he

#print axioms torus_longest
#print axioms map_minus
end PhaseTwo.Manuscript.Forms.Comparison
