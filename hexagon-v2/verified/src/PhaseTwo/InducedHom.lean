import PhaseTwo.InducedHomForm
import PhaseTwo.InducedHomTransfer
import PhaseTwo.InducedHomGeometric

/-! # Schur's lemma for the ground-field costandard modules on a split chart -/
namespace PhaseTwo.InducedHom
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (red : G.Reductive) (hs : UpperField.Matches F σ) (d : F.Data)
    {a b : F.P}
open GroundSection GroundFiltration
variable {V : G.frobeniusTwist.Representation (induced d a)}
    {W : G.frobeniusTwist.Representation (induced d b)}

include red hs

/-- A nonzero homomorphism to a distinct label strictly lowers height. -/
theorem zero_of_le (hV : V.TestMap G.frobeniusTwist.leftRegular.rep (induced d a).subtype)
    (hW : W.TestMap G.frobeniusTwist.leftRegular.rep (induced d b).subtype)
    (hh : d.height a ≤ d.height b) (hn : a ≠ b)
    (T : induced d a →ₗ[K] induced d b) (hT : V.Intertwines W T) : T = 0 := by
  obtain ⟨p⟩ := exists_form red hs d hV
  obtain ⟨q⟩ := exists_form red hs d hW
  obtain ⟨r,hr⟩ := root_structure L _ (red.extendField L) F d
  apply transport_zero p q
  apply geometric_zero (r.sectionData hr (red.extendField L)) hh hn
  intro g x
  have h := transport_act p q T hT g x
  rw [Induced.onPoints,Induced.onPoints] at h
  exact h

theorem zero (ha : d.Dominant a) (hb : d.Dominant b)
    (hV : V.TestMap G.frobeniusTwist.leftRegular.rep (induced d a).subtype)
    (hW : W.TestMap G.frobeniusTwist.leftRegular.rep (induced d b).subtype)
    (hh : d.height a = d.height b) (hn : a ≠ b)
    (T : induced d a →ₗ[K] induced d b) (hT : V.Intertwines W T) : T = 0 := by
  have _ := nontrivial red hs d ha
  have _ := nontrivial red hs d hb
  exact zero_of_le red hs d hV hW hh.le hn T hT

theorem scalar_any (hV : V.TestMap G.frobeniusTwist.leftRegular.rep (induced d a).subtype)
    (T : induced d a →ₗ[K] induced d a) (hT : V.Intertwines V T) :
    ∃ c : K, T = c • LinearMap.id := by
  obtain ⟨p⟩ := exists_form red hs d hV
  obtain ⟨r,hr⟩ := root_structure L _ (red.extendField L) F d
  have ht (g x) : transport p p T (inducedAct d.weights a g x) =
      inducedAct d.weights a g (transport p p T x) := by
    have h := transport_act p p T hT g x
    rw [Induced.onPoints] at h
    exact h
  obtain ⟨c,h⟩ := geometric_scalar (r.sectionData hr (red.extendField L)) _ ht
  exact transport_scalar p h

theorem scalar_unique (ha : d.Dominant a)
    (hV : V.TestMap G.frobeniusTwist.leftRegular.rep (induced d a).subtype)
    (T : induced d a →ₗ[K] induced d a) (hT : V.Intertwines V T) :
    ∃! c : K, T = c • LinearMap.id := by
  let _ := nontrivial red hs d ha
  obtain ⟨x,hx⟩ := exists_ne (0 : induced d a)
  obtain ⟨c,hc⟩ := scalar_any red hs d hV T hT
  refine ⟨c,hc,fun b hb => ?_⟩
  exact smul_left_injective K hx (congrArg (fun f : induced d a →ₗ[K] induced d a => f x)
    (hb.symm.trans hc))

theorem scalar (ha : d.Dominant a)
    (hV : V.TestMap G.frobeniusTwist.leftRegular.rep (induced d a).subtype)
    (T : induced d a →ₗ[K] induced d a) (hT : V.Intertwines V T) :
    ∃ c : K, T = c • LinearMap.id := (scalar_unique red hs d ha hV T hT).exists

end
end PhaseTwo.InducedHom
