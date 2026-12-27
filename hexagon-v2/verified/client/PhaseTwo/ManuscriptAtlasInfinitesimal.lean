import PhaseTwo.ManuscriptAtlasComponent

/-!
# Automatic infinitesimal stability at the generic point
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain R] [CharP R 2]

theorem RegularAction.lie (hr : RegularAction X T) (sep : G.separating) (hs : Stalk P L I)
    (hi : ∀ g, ∀ x ∈ idealSet I, translate X E g x ∈ idealSet I)
    (w : G.lie) {x : E} (hx : x ∈ L) :
    ∃ h : diff X E w x ∈ L, (⟨x,hx⟩ : L) ∈ I → (⟨_,h⟩ : L) ∈ I := by
  obtain ⟨a,b,c,hb,he,ha⟩ := hr.derivative (I := I) sep hs.prime w ((germ_iff hs).mpr hx)
  let r : L := ⟨_,(hs.base a).choose⟩
  let s : L := ⟨_,(hs.base b).choose⟩
  let t : L := ⟨_,(hs.base c).choose⟩
  obtain ⟨u,hu⟩ := (hs.unit s (mt (hs.base b).choose_spec.mp hb)).exists_right_inv
  have eq : diff X E w x = ((r - (⟨x,hx⟩ : L)*t)*u : L) := by
    change diff X E w x = ((a : E) - x*c)*u
    rw [←he,mul_assoc,show (b : E)*u = 1 from congrArg Subtype.val hu,mul_one]
  refine ⟨eq.symm ▸ Subtype.property _,fun hx' => ?_⟩
  have hm : r ∈ I :=
    (hs.base a).choose_spec.mpr (ha (fun g => hi g x ⟨hx,hx'⟩) hs)
  exact (show (⟨_,_⟩ : L) = _ from Subtype.ext eq).symm ▸
    I.mul_mem_right u (I.sub_mem hm (I.mul_mem_right t hx'))

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsNoetherianRing T] [IsFractionRing T E]

theorem Stable.invariant (h : Stable X ⊤ Z) (red : G.Reductive) (hr : RegularAction X T)
    (hp : P ∈ Z.minimalPrimes) : InvariantPoint X P := by
  obtain ⟨L,I,hs⟩ := stalk_exists hp.1.1
  have hc : G.Connected ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
    ((G.reductive_iff_closed).mp red).2.1
  have hi := fun g => h.ideal hc hp hs g trivial
  have hl := hr.lie (G.separating_of_smooth red.smooth) hs hi
  exact ⟨L,I,hs,⟨fun g => h.ring hc hp hs g trivial,fun w _ hx => (hl w hx).choose⟩,
    ⟨hi,fun w _ hx => ⟨_,(hl w hx.choose).choose_spec hx.choose_spec⟩⟩⟩

end
end PhaseTwo.ManuscriptEmbedding.Atlas
