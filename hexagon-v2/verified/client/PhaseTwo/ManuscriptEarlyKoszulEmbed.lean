import PhaseTwo.ManuscriptEarlyKoszulFreeFace

/-! # The face algebra as a multisection ring with explicit coefficients -/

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
variable (C : Coordinates d J I) (sep : G.separating)
open AddMonoidAlgebra
variable [Infinite K]

def scalar : cartanFace d J →ₐ[K] A :=
  (d.asFunction sep).comp (faceIncl d J)

theorem scalar_incl (i : face d J) (x : (cartanFaceFamily d J).space i) :
    G.regular (scalar (J := J) (d := d) sep ((cartanFaceFamily d J).incl i x)) = x.val := by
  rw [scalar,AlgHom.comp_apply,faceIncl_incl]
  exact d.asFunction_incl sep (faceToΛ d J i) x

def term (i : face d J) :
    (cartanFaceFamily d J).space i →ₗ[K] AddMonoidAlgebra A (D I) where
  toFun x := single (C.code i) (scalar sep ((cartanFaceFamily d J).incl i x))
  map_add' := by intro x y;rw [map_add,map_add,single_add]
  map_smul' := by intro c x;rw [map_smul,map_smul, RingHom.id_apply,smul_single]

def embed : cartanFace d J →ₐ[K] AddMonoidAlgebra A (D I) :=
  (cartanFaceFamily d J).lift (C.term sep)
    (by
      change single (C.code 0) (scalar sep ((cartanFaceFamily d J).incl 0 _)) = _
      rw [map_zero,IndexedAlgebra.incl_unit,map_one,one_def])
    (by
      intro i j x y
      change single (C.code (i+j)) (scalar sep ((cartanFaceFamily d J).incl (i+j) _)) =
        single (C.code i) (scalar sep ((cartanFaceFamily d J).incl i x)) *
        single (C.code j) (scalar sep ((cartanFaceFamily d J).incl j y))
      rw [← IndexedAlgebra.incl_mul,map_mul,map_add,single_mul_single])

theorem embed_incl (i : face d J) (x : (cartanFaceFamily d J).space i) :
    C.embed sep ((cartanFaceFamily d J).incl i x) =
      single (C.code i) (scalar sep ((cartanFaceFamily d J).incl i x)) := by
  rw [embed,IndexedAlgebra.lift_incl]
  rfl

theorem coeff (z : cartanFace d J) (i : face d J) :
    G.regular ((C.embed sep z).coeff (C.code i)) = z.val.coeff i := by
  induction z using (cartanFaceFamily d J).induction with
  | zero => rw [map_zero,coeff_zero,Finsupp.zero_apply,map_zero];rfl
  | add x y hx hy =>
    rw [map_add,coeff_add,Finsupp.add_apply,map_add,hx,hy]
    rfl
  | hom j x =>
    rw [C.embed_incl,IndexedAlgebra.incl_val,coeff_single,coeff_single]
    by_cases h : i = j
    · subst i
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same,scalar_incl]
    rw [Finsupp.single_eq_of_ne (C.inj.ne h),Finsupp.single_eq_of_ne h,map_zero]

theorem embed_inj : Function.Injective (C.embed sep) := by
  intro x y h
  apply Indexed.ext
  intro i
  rw [← C.coeff sep x,← C.coeff sep y,h]

theorem support_code (z : cartanFace d J) (a : D I) (ha : (C.embed sep z).coeff a ≠ 0) :
    ∃ i : face d J, C.code i = a ∧ z.val.coeff i ≠ 0 := by
  by_cases h : ∃ i, C.code i = a
  · obtain ⟨i,rfl⟩ := h
    refine ⟨i,rfl,?_⟩
    rw [← C.coeff sep,← map_zero G.regular]
    exact (regular_injective sep).ne ha
  exfalso
  apply ha
  clear ha
  induction z using (cartanFaceFamily d J).induction with
  | zero => rw [map_zero,coeff_zero,Finsupp.zero_apply]
  | add x y hx hy => rw [map_add,coeff_add,Finsupp.add_apply,hx,hy,add_zero]
  | hom i x =>
    rw [C.embed_incl,coeff_single,Finsupp.single_eq_of_ne (fun e => h ⟨i,e.symm⟩)]

end Coordinates

end
end PhaseTwo.Manuscript.Koszul
