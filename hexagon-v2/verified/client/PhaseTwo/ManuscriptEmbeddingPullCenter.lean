import PhaseTwo.ManuscriptEmbeddingPullNormal
import PhaseTwo.ManuscriptEmbeddingOperations
import PhaseTwo.ManuscriptEmbeddingCharts

/-!
# Descent of simultaneous compatibility along a quotient of orbit covers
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
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
    {L : Type} [Field L] [Algebra R E] [Algebra S L] {q : R →ₐ[K] S}
    {x x' : E} {y y' : L}

variable [Algebra K E] [Algebra K L] [IsScalarTower K R E] [IsScalarTower K S L]
    [IsDomain S] {T : Subalgebra K L}

variable [IsFractionRing R E] [IsFractionRing S L] {I : Ideal T}

def preideal (q : R →ₐ[K] S) (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] {T : Subalgebra K L} (I : Ideal T) : Ideal (pull q E T) :=
  Ideal.comap (specialize q E T) I

theorem preideal_mem (h : Residue q x y) : x ∈ idealSet (preideal q E I) ↔ y ∈ idealSet I := by
  constructor
  · rintro ⟨hx,hi⟩
    let a : pull q E T := ⟨x,hx⟩
    have he := h.unique (specialize_spec a)
    rw [he]
    exact ⟨(specialize q E T a).property,hi⟩
  rintro ⟨hy,hi⟩
  have hx := (pull_iff h).mpr hy
  refine ⟨hx,?_⟩
  have he : specialize q E T ⟨x,hx⟩ = (⟨y,hy⟩ : T) :=
    Subtype.ext ((specialize_spec _).unique h)
  change specialize q E T ⟨x,hx⟩ ∈ I
  rwa [he]

variable [IsDomain R] [CharP R 2] [CharP S 2]

theorem pull_invariant (he : X.Equivariant Y q) (h : Invariant Y (T : Set L)) :
    Invariant X (pull q E T : Set E) := by
  constructor
  · rintro g _ ⟨y,hy,k⟩
    exact ⟨_,h.group g _ hy,k.translated he g⟩
  rintro w _ ⟨y,hy,k⟩
  exact ⟨_,h.lie w _ hy,k.derivative he w⟩

theorem preideal_invariant (he : X.Equivariant Y q) (h : Invariant Y (idealSet I)) :
    Invariant X (idealSet (preideal q E I)) := by
  constructor
  · intro g x hx
    obtain ⟨y,_,k⟩ := hx.choose
    exact (preideal_mem (k.translated he g)).mpr (h.group g _ ((preideal_mem k).mp hx))
  intro w x hx
  obtain ⟨y,_,k⟩ := hx.choose
  exact (preideal_mem (k.derivative he w)).mpr (h.lie w _ ((preideal_mem k).mp hx))

variable [IsIntegrallyClosed R]

theorem precenter (he : X.Equivariant Y q) (c : Center Y T I) :
    Center X (pull q E T) (preideal q E I) :=
  ⟨pull_normal q c.normal,fun x hx => pull_unit x (c.unit _ hx),
    pull_invariant he c.stable,preideal_invariant he c.ideal⟩

theorem descend_center {D : E →+ E} {V : S →+ S} {W : L →+ L}
    (he : X.Equivariant Y q) (hq : Function.Surjective q) (h : Compatible F X C D)
    (hw : Extension V W) (hc : ∀ a, V (q a) = q (C a)) (c : Center Y T I)
    {y : L} (hy : y ∈ idealSet I) : W y ∈ idealSet I := by
  obtain ⟨x,k⟩ := specialized (E := E) hq y
  have hm := (preideal_mem k).mpr hy
  have hm' := h.group _ _ (precenter he c) x hm
  exact (preideal_mem (k.operator h.extendsMap hw hc)).mp hm'

end
end PhaseTwo.ManuscriptEmbedding
