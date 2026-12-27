import PhaseTwo.NormalOrbitSplit

/-! # Canonical orbit spaces of a split layer -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

structure Grouped (j : G.Isomorphism (H.extendField E)) (s : Split d W m)
    (a : Decomposition V P Q) where
  change : Change j a.pair.layer W
  action : (E ≃ₐ[K] E) →* Equiv.Perm (↥s.support)
  index : (↥s.support) → a.I
  onto : Function.Surjective index
  orbit : ∀ i l, index i = index l ↔ ∃ σ : E ≃ₐ[K] E, action σ l = i
  transport : ∀ (σ : E ≃ₐ[K] E) i (x : E ⊗[K] Piece P Q),
    s.read (action σ i) (change.e (σ.toLinearMap.rTensor _ x)) = 0 ↔ s.read i (change.e x) = 0
  support : ∀ u x, x ∈ (a.space u).baseChange E ↔
    ∀ i, index i ≠ u → s.read i (change.e x) = 0

variable [FiniteDimensional K E] [IsGalois K E] (s : Split d W m)
    (t : Pair V P Q) (p : Change j t.layer W)
    {R : Type} [CommRing R] [Algebra K R] (b : R ≃ₗ[K] Piece P Q)

def decomp : Decomposition V P Q where
  pair := t
  I := (p.system b s.cells.columns).Index
  finite := p.finite_orbits b s.cells.columns
  space := p.space b s.cells.columns
  indep := (p.spaces b s.cells.columns).1
  full := (p.spaces b s.cells.columns).2
  nonzero := p.space_ne b s.cells.columns
  stable := p.space_stable b s.cells.columns

def grouped : Grouped j s (decomp s t p b) where
  change := p
  action := (p.system b s.cells.columns).action
  index := (p.system b s.cells.columns).index
  onto := (p.system b s.cells.columns).index_onto
  orbit _ _ := (p.system b s.cells.columns).index_iff.trans
    (p.system b s.cells.columns).mem_orbit
  transport τ i x := ((s.read_zero _ _).symm.trans
    (p.move_zero b s.cells.columns τ i x)).trans (s.read_zero i _)
  support u x := (p.space_support b s.cells.columns u x).trans
    (forall_congr' fun _ => forall_congr' fun _ => s.read_zero _ _)

end PhaseTwo.NormalOrbit
