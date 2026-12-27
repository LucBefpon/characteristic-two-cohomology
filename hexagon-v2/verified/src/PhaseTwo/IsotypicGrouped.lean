import PhaseTwo.IsotypicSplit
import PhaseTwo.IsotypicSupport
import PhaseTwo.GaloisLayerData

/-! # Recognizing an orbit decomposition over the original field -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open GroundFiltration GroundSection
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    (s : Split d W m c)
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
open HeightKernel GaloisLayer

/-- The scalar extension of each summand is exactly an orbit of complete isotypic rows.
The Galois action is the action on the given layer of the actual representation. -/
structure Grouped (j : G.frobeniusTwist.Isomorphism (H.extendField E))
    (s : Split d W m c) (a : Decomposition V P Q) where
  change : Change j a.pair.layer W
  action : (E ≃ₐ[K] E) →* Equiv.Perm (↥s.support)
  index : (↥s.support) → a.I
  onto : Function.Surjective index
  orbit : ∀ i l, index i = index l ↔ ∃ σ : E ≃ₐ[K] E, action σ l = i
  transport : ∀ (σ : E ≃ₐ[K] E) i (x : E ⊗[K] Piece P Q),
    (∀ k, s.e (change.e (σ.toLinearMap.rTensor _ x)) ⟨action σ i,k⟩ = 0) ↔
      ∀ k, s.e (change.e x) ⟨i,k⟩ = 0
  support : ∀ u x, x ∈ (a.space u).baseChange E ↔
    ∀ i, index i ≠ u → ∀ k, s.e (change.e x) ⟨i,k⟩ = 0

variable [FiniteDimensional K E] [IsGalois K E]
    (t : Pair V P Q) (p : Change j t.layer W)
    {R : Type} [CommRing R] [Algebra K R] (b : R ≃ₗ[K] Piece P Q)

def Change.decomposition {I : Type} [Finite I] (r : Columns W I) :
    Decomposition V P Q where
  pair := t
  I := (p.system b r).Index
  finite := p.finite_orbits b r
  space := p.space b r
  indep := (p.spaces b r).1
  full := (p.spaces b r).2
  nonzero := p.space_ne b r
  stable := p.space_stable b r

variable [Algebra.FiniteType E B] [CharP L 2] (red : G.Reductive) (hs : UpperField.Matches F σ)

def grouped : Grouped j s (Change.decomposition t p b (splitRows s red hs).columns) where
  change := p
  action := (p.system b (splitRows s red hs).columns).action
  index := (p.system b (splitRows s red hs).columns).index
  onto := (p.system b (splitRows s red hs).columns).index_onto
  orbit _ _ := (p.system b (splitRows s red hs).columns).index_iff.trans
    (p.system b (splitRows s red hs).columns).mem_orbit
  transport τ i x := ((split_zero s red hs _ _).symm.trans
    (p.move_zero b (splitRows s red hs).columns τ i x)).trans (split_zero s red hs i _)
  support u x := (p.space_support b (splitRows s red hs).columns u x).trans
    (forall_congr' fun _ => forall_congr' fun _ => split_zero s red hs _ _)

include p red hs in
theorem grouped_exists [Module.Finite K (Piece P Q)] :
    ∃ a : Decomposition V P Q, Nonempty (Grouped j s a) := by
  let e := (Module.finBasis K (Piece P Q)).equivFun.symm
  exact ⟨_,⟨grouped s t p e red hs⟩⟩
end
end PhaseTwo.Isotypic
