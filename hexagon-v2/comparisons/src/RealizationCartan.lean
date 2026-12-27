import RealizationBorel
import CharTwo.LocalTorusCell

/-! # A matched characteristic-zero target has the required Cartan

Reflection closure transports across the actual match. The cascade
reverses height. Strictly positive cocharacters, including perturbations
at height zero, force every nonzero adjoint weight into one of the two
signs of the given root list.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.Lattice.Diagonal Realization
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {a : D.P} {v : H.lie}
  {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

theorem Realization.perturb (hp : E.PositiveHeights) (ha : a ≠ 0) (hn : 0 ≤ E.height a) :
    ∃ η : D.Y, (∀ b ∈ E.roots, 0 < Lattice.pair b η) ∧ 0 < Lattice.pair a η := by
  let m : ℤ := ∑ b ∈ E.roots, |Lattice.pair b a|
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(m+1) • E.twiceRho + a,fun b hb => ?_,?_⟩
  · have hl : |Lattice.pair b a| ≤ m := Finset.single_le_sum (f := fun c => |Lattice.pair c a|)
      (fun _ _ => abs_nonneg _) hb
    have hb' : 0 < Lattice.pair b E.twiceRho := hp b hb
    have ht : 1 ≤ Lattice.pair b E.twiceRho := by omega
    have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ m+1 by omega)
    rw [pair_add,right_smul]
    have hle := neg_le_abs (Lattice.pair b a)
    omega
  rw [pair_add,right_smul]
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! he
    exact ha (funext he)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) hn)
    (Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩)

theorem Match.transferSigned (e : Match d E) (hd : d.Signed) : E.Signed := by
  intro x hx y hy
  obtain ⟨b,rfl⟩ := e.wt.surjective x
  obtain ⟨c,rfl⟩ := e.wt.surjective y
  rw [e.reflection ((e.positive _).mp hx),← map_neg,e.positive,e.positive]
  exact hd _ ((e.positive _).mp hx) _ ((e.positive _).mp hy)

variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]

theorem Realization.rootOfNonnegative (hp : E.PositiveHeights)
    (ha : a ≠ 0) (hn : 0 ≤ E.height a) (hv : v ≠ 0) (hw : D.T.Weight a v) :
    a ∈ E.roots := by
  obtain ⟨η,hη,hη'⟩ := perturb hp ha hn
  obtain ⟨p,hp'⟩ := torusFormal E hw
  let q : D.T.WeightPath a v :=
    ⟨p.path ha,p.scaled ha,fun b => by rw [p.coeff,hp']⟩
  have he : D.T.rising η ≤ D.plus := by
    rw [← contractedBorel (E := E) hη]
    exact le_sup_right
  exact (E.positive _).mpr ⟨ha,_,q.inside (fun x => he (q.rising hη' x)),hv,hw⟩

theorem Realization.rootSupport (hs : E.Signed) : E.RootSupport := by
  intro x hx y hy hw
  rcases le_or_gt 0 (E.height x) with h|h
  · exact .inl (rootOfNonnegative hs.positive hx h hy hw)
  obtain ⟨n,hn⟩ := E.cascade_normalizes
  have he : E.cascadeAction x ≠ 0 := fun hz => hx (by
    rw [← E.cascade_involution x,hz,map_zero])
  have hh := rootOfNonnegative hs.positive he (by rw [hs.height];omega)
    ((localAdEquiv n).map_ne_zero_iff.mpr hy) (Implements.adjoint hn hw)
  have hf := hs.cascade_negative hh
  rw [E.cascade_involution] at hf
  exact .inr hf

theorem cartanOfSigned (hs : E.Signed) : Cartan E :=
  ⟨centralLie hs.positive,rootSupport hs⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Match.targetGeometry (e : Match d E) (red : G.Reductive) : Geometry E :=
  e.geometry red (smoothTarget H) (cartanOfSigned (e.transferSigned (d.index_geometry red).1.signed))

#print axioms Match.transferSigned
#print axioms Realization.rootSupport
#print axioms cartanOfSigned
#print axioms Match.targetGeometry
end PhaseTwo.Manuscript.Forms
