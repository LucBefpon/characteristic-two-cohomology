import PhaseTwo.ManuscriptEarlyKoszulFreeFace

/-! # Weights, heights and internal degrees in free coordinates -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] 
  [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ} {J : Finset F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Orbit PhaseTwo.ManuscriptLate.Generators
open CharTwo.Extension.OrbitGeometry CharTwo.Extension2C.PoincareOrbits
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines

namespace Coordinates
variable (C : Coordinates d J I)

def basis (i : I) : face d J :=
  (C.surj _ (atom_nonneg i)).choose

theorem code_basis (i : I) : C.code (C.basis i) = atom i :=
  (C.surj _ (atom_nonneg i)).choose_spec

variable [Fintype I]

theorem basis_indecomposable (i : I) :
    Indecomposable (⊤ : AddSubmonoid (face d J)) (C.basis i) := by
  have h : size (C.code (C.basis i)) = 1 := by rw [C.code_basis,size_atom]
  refine ⟨trivial,?_,?_⟩
  · intro he
    rw [he,map_zero,map_zero] at h
    exact zero_ne_one h
  intro x _ y _ he
  rw [← he,map_add,map_add] at h
  have hx := size_nonneg (C.pos x)
  have hy := size_nonneg (C.pos y)
  suffices C.code x = 0 ∨ C.code y = 0 from this.imp
    (fun h => C.inj (h.trans (map_zero _).symm)) (fun h => C.inj (h.trans (map_zero _).symm))
  exact (show size (C.code x) = 0 ∨ size (C.code y) = 0 by omega).imp
    (size_eq (C.pos x)) (size_eq (C.pos y))

def weight : D I →+ F.P where
  toFun a := ∑ i, a i • (C.basis i).val
  map_zero' := by simp
  map_add' := by intro a b;simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem weight_code (x : face d J) : C.weight (C.code x) = x.val := by
  have h : ∑ i, (C.code x i).toNat • C.basis i = x := by
    apply C.inj
    rw [map_sum]
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · rw [map_nsmul,C.code_basis,Pi.smul_apply,atom,ite_eq_left rfl,
        nsmul_eq_mul,mul_one,Int.toNat_of_nonneg (C.pos x j)]
    · intro i _ hi
      rw [map_nsmul,C.code_basis,Pi.smul_apply,atom,ite_eq_right hi,smul_zero]
    · simp
  have h' := congrArg (face d J).subtype h
  rw [map_sum] at h'
  refine Eq.trans (Finset.sum_congr rfl ?_) h'
  intro i _
  rw [map_nsmul,← natCast_zsmul,Int.toNat_of_nonneg (C.pos x i)]
  rfl

theorem dominant (a : D I) (ha : 0 ≤ a) : d.Dominant (C.weight a) := by
  obtain ⟨x,rfl⟩ := C.surj a ha
  rw [C.weight_code]
  exact x.property.1.2

def ht : D I →+ ℤ where
  toFun a := d.height (C.weight a)
  map_zero' := by rw [map_zero,d.height_zero]
  map_add' := by intro a b;rw [map_add,d.height_add]

def deg : D I →+ ℤ where
  toFun a := d.degree (C.weight a)
  map_zero' := by rw [map_zero,d.degree_zero]
  map_add' := by intro a b;rw [map_add,d.degree_add]

theorem ht_code (i : face d J) : C.ht (C.code i) = d.height i.val :=
  congrArg d.height (C.weight_code i)

theorem deg_code (i : face d J) : C.deg (C.code i) = d.degree i.val :=
  congrArg d.degree (C.weight_code i)

theorem nonneg (ha : 0 ≤ a) : 0 ≤ C.ht a := by
  obtain ⟨i,rfl⟩ := C.surj _ ha
  rw [C.ht_code]
  exact d.height_nonneg (faceToΛ d J i)

theorem positive (e : d.Expansion) (ha : 0 ≤ a) (hn : a ≠ 0) : 0 < C.deg a := by
  obtain ⟨i,rfl⟩ := C.surj _ ha
  rw [C.deg_code]
  apply e.degree_pos (i := faceToΛ d J i)
  intro hi
  apply hn
  rw [(faceToΛ_injective d J) (hi.trans (map_zero _).symm),map_zero]

theorem sums (a : D I) (ha : 0 ≤ a) (n : ℕ) (hn : size a = n) :
    Sums (degrees d J) n (C.deg a) := by
  refine sums_of_size C.deg _ ?_ ha hn
  intro i
  have h := Int.toNat_of_nonneg (d.degree_nonneg (faceToΛ d J (C.basis i)))
  rw [← C.code_basis,C.deg_code]
  exact ⟨_,⟨C.basis i,C.basis_indecomposable i,h.symm⟩,h⟩

end Coordinates

end
end PhaseTwo.Manuscript.Koszul
