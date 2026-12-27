import PhaseTwo.ManuscriptEmbeddingResidue

/-!
# Pullback of local subalgebras by specialization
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

theorem residue_scalar (q : R →ₐ[K] S) (c : K) :
    Residue q (algebraMap K E c) (algebraMap K L c) := by
  have h := residue_base (E := E) (L := L) q (algebraMap K R c)
  rwa [q.commutes,←IsScalarTower.algebraMap_apply K R E,←IsScalarTower.algebraMap_apply K S L] at h

def pull (q : R →ₐ[K] S) (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] (T : Subalgebra K L) : Subalgebra K E where
  carrier := {x | ∃ y ∈ T, Residue q x y}
  one_mem' := ⟨1,T.one_mem,residue_one⟩
  zero_mem' := ⟨0,T.zero_mem,residue_zero⟩
  add_mem' := by
    rintro x x' ⟨y,hy,h⟩ ⟨y',hy',h'⟩
    exact ⟨_,T.add_mem hy hy',h.add h'⟩
  mul_mem' := by
    rintro x x' ⟨y,hy,h⟩ ⟨y',hy',h'⟩
    exact ⟨_,T.mul_mem hy hy',h.mul h'⟩
  algebraMap_mem' c := ⟨_,T.algebraMap_mem c,residue_scalar q c⟩

theorem pull_top (q : R →ₐ[K] S) (T : Subalgebra K L) :
    pull q E T ≤ pull q E (⊤ : Subalgebra K L) := by
  rintro _ ⟨y,_,h⟩
  exact ⟨y,trivial,h⟩

theorem pull_point (x : pull q E T) : ∃ y : T, Residue q (x : E) (y : L) := by
  obtain ⟨y,hy,h⟩ := x.property
  exact ⟨⟨y,hy⟩,h⟩

variable [IsDomain R] [IsFractionRing R E] [IsFractionRing S L]

def specialize (q : R →ₐ[K] S) (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] (T : Subalgebra K L) : pull q E T →ₐ[K] T where
  toFun x := (pull_point x).choose
  map_one' := Subtype.ext ((pull_point _).choose_spec.unique residue_one)
  map_zero' := Subtype.ext ((pull_point _).choose_spec.unique residue_zero)
  map_mul' x y := Subtype.ext ((pull_point _).choose_spec.unique
    ((pull_point x).choose_spec.mul (pull_point y).choose_spec))
  map_add' x y := Subtype.ext ((pull_point _).choose_spec.unique
    ((pull_point x).choose_spec.add (pull_point y).choose_spec))
  commutes' c := Subtype.ext ((pull_point _).choose_spec.unique (residue_scalar q c))

omit [IsDomain R] in
theorem specialize_spec (x : pull q E T) : Residue q (x : E) (specialize q E T x : L) :=
  (pull_point x).choose_spec

omit [IsDomain R] in
theorem pull_iff (h : Residue q x y) : x ∈ pull q E T ↔ y ∈ T := by
  constructor
  · rintro ⟨z,hz,k⟩
    exact h.unique k ▸ hz
  exact fun hy => ⟨y,hy,h⟩

omit [IsDomain R] in
theorem pull_unit (x : pull q E T) (h : IsUnit (specialize q E T x)) : IsUnit x := by
  obtain ⟨z,hz⟩ := h.exists_right_inv
  let y := specialize q E T x
  have he : (y : L)*z = 1 := congrArg Subtype.val hz
  have hy : (y : L) ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hx := specialize_spec x
  have hxne : (x : E) ≠ 0 := by
    intro h₀
    rw [h₀] at hx
    exact hy (hx.unique residue_zero)
  have hi : (y : L)⁻¹ ∈ T := by rw [inv_eq_of_mul_eq_one_right he]; exact z.property
  exact IsUnit.of_mul_eq_one (⟨(x : E)⁻¹,(pull_iff (hx.inv hy)).mpr hi⟩ : pull q E T)
    (Subtype.ext (mul_inv_cancel₀ hxne))

end
end PhaseTwo.ManuscriptEmbedding
