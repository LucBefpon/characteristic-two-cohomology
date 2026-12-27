import EveCartierCompare
import PhaseTwo.HeightKernelLabel
import CharTwo.VertexCartanCharacter
import CharTwo.VertexFShift

/-!
# The cup grading of the dense trace and its multiplier

Transport along the released splitting and bar comparison. The top
positive-root product after the even projection preserves each whole
cup piece. Its value on the frame multiplier has degree D, so the
squared trace lowers cup degree by D.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Vertex.Regular CharTwo.Vertex.FRegular
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Orbit
open PhaseTwo.ManuscriptEmbedding PhaseTwo.Trace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

section Graded
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [CharP R 2]
    {H : ℤ → R → Prop} (L : Grading (algebraMap K R) H)

include L in
theorem square_component (x : R) (q : ℤ) : L.proj (q+q) (x^2) = (L.proj q x)^2 := by
  obtain ⟨T,hT⟩ := L.decompose x
  rw [← hT,map_sum]
  change L.proj (q+q) (frobenius R 2 _) = frobenius R 2 _
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [frobenius_def,sq,L.on_pure (L.multiply (L.homogeneous i x) (L.homogeneous i x)),
    L.on_pure (L.homogeneous i x)]
  by_cases h : q = i
  · rw [ite_eq_left h,ite_eq_left (by omega),frobenius_def,sq]
  rw [ite_eq_right h,ite_eq_right (by omega),map_zero]

variable [IsDomain R] {q : ℤ} {x : R}
include L in
theorem half_square (hx : H (q+q) (x^2)) : H q x :=
  (L.fixed_iff _ _).mp (frobenius_inj R 2 ((square_component L x q).symm.trans (L.fixed hx)))

include L in
theorem degrees_of_square (hx : H q (x^2)) (hn : x ≠ 0) :
    ∃ j : ℤ, H j x ∧ q = j+j := by
  obtain ⟨T,hT⟩ := L.decompose x
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hT.trans_ne hn)
  have h : q = j+j := by
    by_contra he
    have hh := L.on_pure hx (j+j)
    rw [square_component,ite_eq_right (Ne.symm he)] at hh
    exact pow_ne_zero 2 hj hh
  exact ⟨j,half_square L (h ▸ hx),h⟩
end Graded

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def piece (red : G.Reductive) (q : ℤ) : Submodule K (Untwist K G.T) :=
  (G.untwistGrading.part q).comap (cupMap red).toLinearMap

theorem piece_stable (red : G.Reductive) (q : ℤ) (g : G.Point K)
    (a : Untwist K G.T) (ha : a ∈ piece red q) :
    (G.tateUntwist red.smooth).act g a ∈ piece red q := by
  change cupMap red ((G.tateUntwist red.smooth).act g a) ∈ G.untwistGrading.part q
  rw [← Equivariant.on_act (cup_equivariant red),← act_rep]
  exact untwistGrading_stable red.smooth q g _ ha

theorem highest_piece (red : G.Reductive) {μ : F.P} {a : Untwist K G.T} {q : ℕ}
    (h : d.weights.Highest (G.tateUntwist red.smooth).rep.onPoints μ a)
    (hq : d.degree μ = q) : a ∈ piece red q := by
  let β := mapU G.barExt.toAlgHom
  let e := β.comp (cupMap red)
  have he (g : G.Point K) :
      (G.extUntwist red.smooth).act g (e a) = e ((G.tateUntwist red.smooth).act g a) := by
    rw [show e = β.comp (cupMap red) from rfl,AlgHom.comp_apply,AlgHom.comp_apply,
      ← Equivariant.on_act (cup_equivariant red)]
    unfold extUntwist cupUntwist
    rw [untwist_act,untwist_act]
    exact congrArg (Untwist.of K _) (Equivariant.on_act G.bar_to_ext g _)
  have hh : d.weights.Highest (G.extUntwist red.smooth).rep.onPoints μ (e a) := by
    refine ⟨(d.eig_iff _).mpr fun t => ?_,fun g hg => ?_⟩
    · rw [act_rep,he,← act_rep,(d.eig_iff _).mp h.1 t,map_smul]
    rw [act_rep,he,← act_rep,h.2 g hg]
  change cupMap red a ∈ G.untwistGrading.part q
  rw [untwistGrading_nat,Untwist.mem_sub,← G.barExt_mem_iff]
  exact Untwist.mem_sub.mp (PhaseTwo.HeightKernel.highest_homogeneous red d hh hq)

variable {p : d.RootGroups} {red : G.Reductive} {j : Untwist K G.T →ₐ[K] A}
    {C : Untwist K G.T →+ Untwist K G.T} {v z : Untwist K G.T}

/-- This identifies the generator with the released positive-root operator
after its even-weight projection, including the normalizing denominator. -/
theorem borel_formula (f : Frame p (G.tateUntwist red.smooth) j C v z) :
    borel p (j z) ≠ 0 ∧ ∀ y, borel p (j y) = borel p (j z) * j (C y)^2 := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let q := d.orderSectionData red
  refine ⟨?_,f.chart.decompose red f.roots hd rank q.expansion q.representative.involutive
    (f.roots.longest rank.central) f.dual f.invariant f.unit⟩
  obtain ⟨c,hc,he⟩ := f.trace
  rw [he]
  exact smul_ne_zero hc ((map_ne_zero_iff j f.chart.inj).mpr f.nonzero)

theorem trace_square_degree (f : Frame p (G.tateUntwist red.smooth) j C v z)
    {q : ℤ} {x : Untwist K G.T} (hx : x ∈ piece red q) :
    (C x)^2 ∈ piece red (q-d.D) := by
  let := red.domain
  let : IsDomain (Untwist K G.H) := ((CharTwo.theoremA K).at_group G red).cohomology_ring.domain
  have hv : v ∈ piece red d.D :=
    highest_piece red (frame_highest (red := red) f) (sum_label red d).2
  obtain ⟨y,hy,he⟩ := f.chart.preserve (G.separating_of_smooth red.smooth) (piece red q)
    (piece_stable red q) hx
  obtain ⟨c,hc,ht⟩ := f.trace
  have he' : y = c • (v * (C x)^2) := by
    apply f.chart.inj
    rw [he,(borel_formula (red := red) f).2,ht,map_smul,map_mul,map_pow,smul_mul_assoc]
  rw [he'] at hy
  have hm : v * (C x)^2 ∈ piece red q := (Submodule.smul_mem_iff _ hc).mp hy
  change G.untwistPart q (cupMap red (v * (C x)^2)) at hm
  rw [map_mul] at hm
  change G.untwistPart _ (cupMap red ((C x)^2))
  apply (G.untwistGrading.fixed_iff _ _).mp
  have hn := (map_ne_zero_iff _ (cup_bijective red).1).mpr f.nonzero
  apply mul_left_cancel₀ hn
  rw [← G.untwistGrading.times (show G.untwistPart d.D (cupMap red v) from hv),
    G.untwistGrading.fixed hm]

theorem multiplier_degree (f : Frame p (G.tateUntwist red.smooth) j C v z) :
    z ∈ piece red d.D := by
  let : IsDomain (Untwist K G.H) := ((CharTwo.theoremA K).at_group G red).cohomology_ring.domain
  let : CharP (Untwist K G.H) 2 := charP_of_injective_algebraMap (algebraMap K _).injective 2
  have hv : v ∈ piece red d.D :=
    highest_piece red (frame_highest (red := red) f) (sum_label red d).2
  apply half_square G.untwistGrading (x := cupMap red z)
  rw [← map_pow,f.square,map_mul]
  exact G.untwistGrading.multiply hv (piece_stable red _ p.n v hv)

theorem trace_degree (f : Frame p (G.tateUntwist red.smooth) j C v z) :
    Shift (fun q x => x ∈ piece red q) d.D C := by
  let : IsDomain (Untwist K G.H) := ((CharTwo.theoremA K).at_group G red).cohomology_ring.domain
  let : CharP (Untwist K G.H) 2 := charP_of_injective_algebraMap (algebraMap K _).injective 2
  intro q x hx hn
  have he : G.untwistPart (q-d.D) ((cupMap red (C x))^2) := by
    rw [← map_pow]
    exact trace_square_degree (red := red) f hx
  obtain ⟨i,hi,heq⟩ := degrees_of_square G.untwistGrading he
    ((map_ne_zero_iff _ (cup_bijective red).1).mpr hn)
  exact ⟨i,hi,by omega⟩

theorem splitting_degree (f : Frame p (G.tateUntwist red.smooth) j C v z) :
    Shift (fun q x => x ∈ piece red q) 0 (sectionMap C z) := by
  intro q x hx hn
  have h : z*x ∈ piece red ((d.D : ℤ)+q) := by
    change G.untwistPart _ (cupMap red (z*x))
    rw [map_mul]
    exact G.untwistGrading.multiply (multiplier_degree (red := red) f) hx
  obtain ⟨i,hi,he⟩ := trace_degree (red := red) f _ _ h hn
  exact ⟨i,hi,by omega⟩

theorem splitting_odd (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (q : ℤ) {x : Untwist K G.T} (hx : x ∈ piece red (2*q+1)) : sectionMap C z x = 0 := by
  by_contra hn
  obtain ⟨i,_,he⟩ := splitting_degree (red := red) f _ _ hx hn
  omega

#print axioms highest_piece
#print axioms borel_formula
#print axioms multiplier_degree
#print axioms trace_degree
#print axioms splitting_degree
#print axioms splitting_odd
end EveCartier
end
