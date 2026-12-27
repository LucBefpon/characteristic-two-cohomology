import PhaseTwo.ManuscriptEarlyCartanProjection

/-! # Multiplication for the lattice-cut symbol map of Proposition 7.1 -/

namespace PhaseTwo.Manuscript.Cartan
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open CharTwo.Vertex CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Manuscript.Hull
open CharTwo.Extension.FaceCartan (cartanFaceFamily cartanFace)
open AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {L : AddSubgroup F.P} {X : G.AlgebraAction B}
    {a b : F.P} {m n : ℤ} {x y : B}

namespace UpperIso
variable (e : UpperIso d J L X) [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

include red in
theorem scalar_mul (i j : face d J) (hi : i.val ∈ L) (hj : j.val ∈ L)
    (hx : x ∈ Highest d X.rep i.val) (hy : y ∈ Highest d X.rep j.val) :
    e.scalar (i+j) (x*y) = e.scalar i x * e.scalar j y := by
  have h := congrArg₂ (· * ·) (e.scalar_line red i hi hx) (e.scalar_line red j hj hy)
  rw [← h,smul_mul_assoc,mul_smul_comm,e.vector_mul,map_smul,map_smul]
  have h1 : (i+j).val ∈ L := L.add_mem hi hj
  change e.scalar i x • e.scalar j y •
    e.scalar (i+j) (e.vector ⟨(i+j).val,(i+j).property,h1⟩) = _
  rw [e.scalar_vector _ h1,smul_eq_mul,smul_eq_mul,mul_one]

theorem sample_single (x : d.W X.rep m) (i : face d J)
    (hx : x.val ∈ d.weight X.rep i.val) (hi : d.height i.val = m) :
    e.sample red m x = single i (e.scalar i x.val) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [sample_coeff,coeff_single]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left hi,(d.split X.rep).proj_same hx,Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne hj,(d.split X.rep).proj_other (fun h => hj (Subtype.ext h)) hx,
    map_zero,ite_self]

theorem sample_lower (x : d.W X.rep m) (hx : x.val ∈ d.weight X.rep a)
    (ha : d.height a < m) : e.sample red m x = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [sample_coeff]
  split
  · next hi =>
    rw [(d.split X.rep).proj_other (show i.val ≠ a from fun h => ha.ne (h ▸ hi)) hx,map_zero]
    rfl
  rfl

theorem sample_mul_weight (x : d.W X.rep m) (y : d.W X.rep n)
    (hi : x.val ∈ d.weight X.rep a) (hx : x.val ≠ 0)
    (hj : y.val ∈ d.weight X.rep b) (hy : y.val ≠ 0) :
    e.sample red (m+n) (d.Wprod X x y) = e.sample red m x * e.sample red n y := by
  have hxy : (d.Wprod X x y).val ∈ d.weight X.rep (a+b) := d.weight_mul X hi hj
  have hm := d.W_weight X.rep x.property hi hx
  have hn := d.W_weight X.rep y.property hj hy
  rcases hm.lt_or_eq with h | h
  · rw [e.sample_lower red x hi h,zero_mul,e.sample_lower red _ hxy (by rw [height_add]; omega)]
  rcases hn.lt_or_eq with k | k
  · rw [e.sample_lower red y hj k,mul_zero,e.sample_lower red _ hxy (by rw [height_add]; omega)]
  have hx' : x.val ∈ Highest d X.rep a := ⟨⟨Submodule.mem_top,by rw [h]; exact x.property⟩,hi⟩
  have hy' : y.val ∈ Highest d X.rep b := ⟨⟨Submodule.mem_top,by rw [k]; exact y.property⟩,hj⟩
  have ha := e.support red hx' hx
  have hb := e.support red hy' hy
  let i : face d J := ⟨a,ha.1⟩
  let j : face d J := ⟨b,hb.1⟩
  have he : d.height (i+j).val = m+n := (d.height_add a b).trans (congrArg₂ (·+·) h k)
  rw [e.sample_single red x i hi h,e.sample_single red y j hj k,single_mul_single,
    e.sample_single red _ (i+j) hxy he,Wprod_val,e.scalar_mul red i j ha.2 hb.2 hx' hy']

theorem sample_mul (x : d.W X.rep m) (y : d.W X.rep n) :
    e.sample red (m+n) (d.Wprod X x y) = e.sample red m x * e.sample red n y := by
  induction x using d.W_induction X with
  | zero =>
    rw [show d.Wprod X (0 : d.W X.rep m) y = 0 from Subtype.ext (zero_mul _),
      map_zero,map_zero,zero_mul]
  | add x z hx hz =>
    rw [show d.Wprod X (x+z) y = d.Wprod X x y + d.Wprod X z y from Subtype.ext (add_mul _ _ _),
      map_add,map_add,hx,hz,add_mul]
  | weight i x hi hx =>
    induction y using d.W_induction X with
    | zero =>
      rw [show d.Wprod X x (0 : d.W X.rep n) = 0 from Subtype.ext (mul_zero _),
        map_zero,map_zero,mul_zero]
    | add y z hy hz =>
      rw [show d.Wprod X x (y+z) = d.Wprod X x y + d.Wprod X x z from Subtype.ext (mul_add _ _ _),
        map_add,map_add,hy,hz,mul_add]
    | weight j y hj hy => exact e.sample_mul_weight red x y hi hx hj hy

theorem top_mul (m n : ℤ) (x : d.W X.rep m) (y : d.W X.rep n) :
    e.top red (m+n) (d.Wprod X x y) = e.top red m x * e.top red n y := by
  apply atGroup_ext
  intro g
  rw [map_mul,sample_act,sample_act,sample_act,← sample_mul]
  exact congrArg (e.sample red (m+n)) (Subtype.ext (map_mul _ _ _))

theorem top_one : e.top red 0 ⟨1,d.W_one X⟩ = 1 := by
  apply atGroup_ext
  intro g
  rw [map_one,sample_act]
  have h : (⟨X.act g⁻¹ 1,d.W_act X (d.W_one X) g⁻¹⟩ : d.W X.rep 0) = ⟨1,d.W_one X⟩ :=
    Subtype.ext (map_one _)
  rw [h,sample_single _ _ _ 0 (d.weight_one X) d.height_zero]
  have he : e.scalar 0 (e.vector 0) = 1 := e.scalar_vector 0 L.zero_mem
  rw [e.vector_zero] at he
  change single (0 : face d J) (e.scalar 0 1) = _
  rw [he,one_def]

/-- Descent from the height filtration to the Rees quotient. -/
def hull : d.GrW X →ₐ[K] sections d J L :=
  (d.heightFiltration X).descend (C := ↥(sections d J L)) (e.top red) (e.top_one red)
    (fun i j x y => e.top_mul red i j x y)
    (fun _ x h => (e.top_zero red x).mpr h)

theorem hull_term (m : ℤ) (x : d.W X.rep m) :
    e.hull red ((d.heightFiltration X).term m x) = e.top red m x :=
  (d.heightFiltration X).descend_term _ _ _ _ _ _

end UpperIso

end
end PhaseTwo.Manuscript.Cartan
