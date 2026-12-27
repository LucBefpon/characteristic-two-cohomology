import EveSpinReverse

/-! A single comparison at the vector witnesses. Same T, g, w, c, k, y
and Clifford identification on the given flag and the opposite one. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open _root_.PhaseTwo.DerivedCover
open CharTwo.AffineGroup.Flag
open Direct (exponents)
variable [IsAlgClosed K] [Algebra.FiniteType K A] {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

theorem vector_exact (M : Orthogonal.Vector d n alt) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) :
    ∃ (E : Identification (vectorAxis M)) (g : G.Point K) (w : J.P ≃ₗ[ℤ] J.P)
      (c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n) (k : Fin n) (y : J.Y) (d' : (oppositeFlag J).Data),
      ReferenceImage E M.red r ∧
      SignedAt E r J d g w c k y ∧ SignedAt E r (oppositeFlag J) d' g w c k y ∧
      weights c k = (fun i => -M.c.u i) ∧ Prefix M.c.u r w ∧
      Realized (projection M.red M.family) M.red d g w M.c.u r true ∧
      Realized (projection M.red M.family) M.red d' g w (weights c k) r false ∧
      (∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S),
        x ∈ Translation.minus (projection M.red M.family) J w S ↔
          ∃! v : Sˣ, v^2 = 1 ∧ M.spinAxis v = x) ∧
      ∀ t (x : Null G), project (projection M.red M.family) x.val = blocks K alt t (indices n r) →
        Small.preimageIdeal M.red M.family r = RingHom.ker (pull M.red x).toRingHom := by
  obtain ⟨E,_,hI,hker⟩ := released_wedge (complete_vector M) hl hr he
  obtain ⟨g,w,hg,hi,hw,_,_,hs,_,hminus⟩ := vector_result M hl hr he
  obtain ⟨c,k,y,q,hc⟩ := vector_signed_at M E hl hg hi hw
  obtain ⟨d'⟩ := (oppositeFlag J).data_exists M.red
  have hπ := (vector_cover M).isogeny
  have q' := q.reverse M.red d'
  have hb := vector_based M
  refine ⟨E,g,w,c,k,y,d',hI,q,q',hc,hs,
    (vector_slots M).realized M.red hπ (vectorAxis M) hl hr he (vector_axes M) hb hg hw hi,
    q'.realized M.red hπ hl hr he ?_,hminus,hker⟩
  exact hc.symm ▸ opposite_based M.red hb d'

#print axioms vector_exact
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
