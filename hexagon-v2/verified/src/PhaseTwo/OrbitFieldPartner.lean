import PhaseTwo.OrbitFieldOver
import PhaseTwo.OrbitFieldMarked
import PhaseTwo.OrbitFieldSplitPair

/-!
# Automatic descent of the partner closure over imperfect fields

An arbitrary inverse image under a semilinear map need not commute with
inseparable base change. Work instead over a finite Galois splitting field.
There both orbits admit representatives, and the geometric ideal comparison
identifies each of the two candidates independently.
-/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open OrbitFieldSplit

theorem cone_partner_split (c : ConeForm red I x) (h : SplitField.Marked G L) :
    GroupForm red (I.comap (forward red)) x := by
  obtain ⟨_,q,f⟩ := (marked_reps red h x).forms
  let J := ideal (G.involutionAction red.smooth) (involutionEval q.val q.property)
  have g : Forms red I J x := ⟨c,f.group⟩
  rw [g.group_comap]
  exact g.group

theorem group_partner_split (c : GroupForm red J x) (h : SplitField.Marked G L) :
    ConeForm red (J.comap (backward red)) x := by
  obtain ⟨p,_,f⟩ := (marked_reps red h x).forms
  let I := ideal (G.coneAction red.smooth) (LineField.atNull p)
  have g : Forms red I J x := ⟨f.cone,c⟩
  rw [g.cone_comap]
  exact g.cone

theorem ConeForm.partner (c : ConeForm red I x) : GroupForm red (I.comap (forward red)) x := by
  obtain ⟨E,hE,hf,hg,ht,hs⟩ := SplitField.uniform_witness red L
  obtain ⟨y,hy⟩ := over E red x
  rw [hy.group_iff,forward_comap]
  exact cone_partner_split ((hy.cone_iff I).mp c) hs

theorem GroupForm.partner (c : GroupForm red J x) : ConeForm red (J.comap (backward red)) x := by
  obtain ⟨E,hE,hf,hg,ht,hs⟩ := SplitField.uniform_witness red L
  obtain ⟨y,hy⟩ := over E red x
  rw [hy.cone_iff,backward_comap]
  exact group_partner_split ((hy.group_iff J).mp c) hs

theorem ConeForm.pair (c : ConeForm red I x) : Forms red I (I.comap (forward red)) x :=
  ⟨c,c.partner⟩

theorem GroupForm.pair (c : GroupForm red J x) : Forms red (J.comap (backward red)) J x :=
  ⟨c.partner,c⟩

theorem ConeForm.unique (c : ConeForm red I x) : ∃! J, GroupForm red J x :=
  ⟨_,c.partner,fun _ hj => (Forms.group_comap ⟨c,hj⟩).symm⟩

theorem GroupForm.unique (c : GroupForm red J x) : ∃! I, ConeForm red I x :=
  ⟨_,c.partner,fun _ hi => (Forms.cone_comap ⟨hi,c⟩).symm⟩

end
end PhaseTwo.OrbitField
