import PhaseTwo.ManuscriptEmbeddingAffine

/-!
# Normal equivariant embeddings in rational affine charts

A chart is tested at every codimension-one point. On the open orbit its
local ring is a stalk of the affine cover. A boundary component instead
has a translation-invariant generic local ring. G-stable irreducible
subsets are tested at arbitrary primes via the point and Lie actions.
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsDomain R] [Algebra R E] [CharP R 2] [IsScalarTower K R E] [IsFractionRing R E]
    {T : Subalgebra K E} {P : Ideal T} {D : E →+ E}

/-- The local ring and its maximal ideal are stable under translations and
the infinitesimal action at the generic point of the irreducible subset. -/
def InvariantPoint (X : G.AlgebraAction R) {T : Subalgebra K E} (P : Ideal T) : Prop :=
  ∃ (L : Subalgebra K E) (I : Ideal L), Stalk P L I ∧ Invariant X (L : Set E) ∧
    Invariant X (idealSet I)

/-- Equality of both local rings within the common field on the open orbit. -/
def CommonPoint (Q : Ideal R) {T : Subalgebra K E} (P : Ideal T) : Prop :=
  ∃ (L : Subalgebra K E) (I : Ideal L), Stalk P L I ∧ Stalk Q L I

def Boundary (X : G.AlgebraAction R) (T : Subalgebra K E) : Prop :=
  ∀ P : Ideal T, Divisor P → InvariantPoint X P ∨ ∃ Q : Ideal R, CommonPoint Q P

def BDivisor (F : G.Flag) (X : G.AlgebraAction R) {T : Subalgebra K E} (P : Ideal T) : Prop :=
  Divisor P ∧ (InvariantPoint X P ∨ ∃ Q : Ideal R, Divisor Q ∧ BStable F X Q ∧ CommonPoint Q P)

variable [IsIntegrallyClosed T] [IsFractionRing T E]

theorem Compatible.stable (h : Compatible F X C D) (hp : InvariantPoint X P) {x : T}
    (hx : x ∈ P) (hy : D (x : E) ∈ T) : (⟨_,hy⟩ : T) ∈ P := by
  obtain ⟨L,I,hl,hg,hi⟩ := hp
  have c : Center X L I := ⟨hl.normal,hl.unit,hg,hi⟩
  have he := h.group _ _ c x ⟨(hl.base x).choose,(hl.base x).choose_spec.mpr hx⟩
  exact (hl.base ⟨_,hy⟩).choose_spec.mp he.choose_spec

theorem Compatible.divisor (h : Compatible F X C D) (hp : BDivisor F X P) {x : T}
    (hx : x ∈ P) (hy : D (x : E) ∈ T) : (⟨_,hy⟩ : T) ∈ P := by
  rcases hp.2 with hp|⟨Q,hq,hb,L,I,hl,hs⟩
  · exact h.stable hp hx hy
  have he := h.extendsMap.localIdeal hs (h.borel Q hq hb) (x := (x : E))
    ⟨(hl.base x).choose,(hl.base x).choose_spec.mpr hx⟩
  exact (hl.base ⟨_,hy⟩).choose_spec.mp he.choose_spec

variable [IsNoetherianRing T]

theorem Compatible.chart (h : Compatible F X C D) (hb : Boundary X T)
    {x : E} (hx : x ∈ T) : D x ∈ T := by
  refine no_poles fun P hp => ?_
  obtain ⟨L,I,hl,h'⟩ : ∃ (L : Subalgebra K E) (I : Ideal L), Stalk P L I ∧ D x ∈ L := by
    rcases hb P hp with ⟨L,I,hl,hg,hi⟩|⟨Q,L,I,hl,hq⟩
    · have c : Center X L I := ⟨hl.normal,hl.unit,hg,hi⟩
      exact ⟨L,I,hl,(h.group _ _ c.top x ⟨(hl.base ⟨x,hx⟩).choose,Submodule.mem_top⟩).choose⟩
    exact ⟨L,I,hl,h.extendsMap.localize hq x (hl.base ⟨x,hx⟩).choose⟩
  obtain ⟨b,a,hb,he⟩ := hl.present h'
  exact ⟨b,hb,show (b : E)*D x ∈ T by rw [mul_comm,show D x*(b : E) = a from he]; exact a.property⟩

theorem Compatible.split (h : Compatible F X C D) (h1 : C 1 = 1) (hb : Boundary X T) :
    ∃ U : T →+ T, FLinear 1 U ∧ U 1 = 1 ∧ (∀ x : T, (U x : E) = D x) ∧
      (∀ P : Ideal T, InvariantPoint X P → ∀ x ∈ P, U x ∈ P) ∧
      (∀ P : Ideal T, BDivisor F X P → ∀ x ∈ P, U x ∈ P) := by
  let U : T →+ T := {
    toFun := fun x => ⟨D x,h.chart hb x.property⟩
    map_zero' := Subtype.ext (map_zero D)
    map_add' := fun x y => Subtype.ext (map_add D (x : E) (y : E)) }
  refine ⟨U,fun x y => Subtype.ext (h.extendsMap.linear.square (x : E) (y : E)),?_,
    fun _ => rfl,fun _ hp x hx => h.stable hp hx _,fun _ hp x hx => h.divisor hp hx _⟩
  apply Subtype.ext
  have ht := h.extendsMap.base 1
  rw [h1,map_one] at ht
  exact ht

end
end PhaseTwo.ManuscriptEmbedding
