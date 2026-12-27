import AstraSprint.FaceRegular

/-!
# The Cartier operator on the finite-index Cartan algebra

With δ in L, the input coefficient at δ + 2λ lies in L whenever λ does.
Consequently π f = π f π for the face Cartier operator f and weight projection π.
The induced operator π f on the subalgebra is still exhaustive, even when
the lattice index is even. In particular no division by the index is needed.
-/

namespace CharTwo.AstraSprint
noncomputable section
open Vertex Vertex.FRegular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LatticeCut

variable {K B P : Type} [Field K] [CommRing B] [Algebra K B] [AddCommGroup P]
  {M : AddSubmonoid P} (E : IndexedAlgebra K B M) (L : AddSubgroup P)

theorem retract_val (x : algebra E L) : retract E L x.val = x :=
  Subtype.ext x.property

theorem retract_one : retract E L 1 = 1 :=
  Subtype.ext (project_one E L)

/-- The operator induced by projecting the output, with no stability
assumption on the retained subalgebra. -/
def induced (f : E.sums →+ E.sums) : algebra E L →+ algebra E L :=
  (retract E L).comp (f.comp (algebra E L).val.toAddMonoidHom)

theorem induced_exhaustive {f : E.sums →+ E.sums} (hf : Exhaustive f)
    (ht : ∀ x, retract E L (f (project E L x)) = retract E L (f x)) :
    Exhaustive (R := ↥(algebra E L)) (induced E L f) := by
  have h (x : E.sums) : induced E L f (retract E L x) = retract E L (f x) := ht x
  have hi (n : ℕ) (x : E.sums) :
      iterate (R := ↥(algebra E L)) (induced E L f) n (retract E L x) = retract E L (iterate f n x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ, ih, h, iterate_succ]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    change retract E L (f (x.val ^ (2^1) * y.val)) = _
    rw [hf.linear]
    exact retract_mul E L x (f y.val)
  · intro x hx
    obtain ⟨n, y, hy⟩ := hf.reaches x.val (fun hz => hx (Subtype.ext hz))
    exact ⟨n, retract E L y, by rw [← retract_mul, hi, hy, retract_one]⟩
  · obtain ⟨x, hx⟩ := hf.onto
    exact ⟨retract E L x, by rw [h, hx, retract_one]⟩

/-- The regular grading obtained by grouping the retained weights by u. -/
def part (u : M → ℤ) (q : ℤ) (x : algebra E L) : Prop := Indexed.pure E u q x.val

theorem retract_part {u : M → ℤ} {q : ℤ} {x : E.sums} (hx : Indexed.pure E u q x) :
    part E L u q (retract E L x) := by
  intro i hi
  change (project E L x).val.coeff i = 0
  rw [project_coeff, hx i hi, ite_self]

def grading (u : M → ℤ) (g : Regular.Grading (algebraMap K E.sums) (Indexed.pure E u)) :
    Regular.Grading (algebraMap K (algebra E L)) (part E L u) where
  proj q := induced E L (g.proj q)
  homogeneous q x := retract_part E L (g.homogeneous q x.val)
  on_pure {q x} hx p := by
    change retract E L (g.proj p x.val) = _
    rw [g.on_pure (show Indexed.pure E u q x.val from hx)]
    split
    · exact retract_val E L x
    · exact map_zero _
  decompose x := by
    obtain ⟨T, hT⟩ := g.decompose x.val
    refine ⟨T, ?_⟩
    change ∑ q ∈ T, retract E L (g.proj q x.val) = x
    rw [← map_sum, hT, retract_val]
  multiply hx hy := g.multiply hx hy
  scalar c := g.scalar c
  positive hq hx := Subtype.ext (g.positive hq hx)

theorem connected (u : M → ℤ) (hc : Free.Connected K (Indexed.pure E u)) :
    Free.Connected K (part E L u) := by
  intro x hx
  obtain ⟨c, he⟩ := hc x.val hx
  exact ⟨c, Subtype.ext he⟩

theorem induced_shift {f : E.sums →+ E.sums} (u : M → ℤ) {D : ℕ}
    (hf : Shift (Indexed.pure E u) D f) : Shift (part E L u) D (induced E L f) := by
  intro q x hx hn
  change retract E L (f x.val) ≠ 0 at hn
  obtain ⟨j, hj, he⟩ := hf q x.val hx (fun hz => hn (by rw [hz, map_zero]))
  exact ⟨j, retract_part E L hj, he⟩

/-- Stable polynomial cell operators depend only on the retained inputs
when read at a retained output. This implication needs no 2-saturation. -/
theorem retract_op {σ : Type} [Fintype σ] [CharP K 2] [IsAlgClosed K]
    {U : Cell E σ} {δ : M} (h : U.Stable δ) (hδ : δ.val ∈ L) (x : E.sums) :
    retract E L (h.op (project E L x)) = retract E L (h.op x) := by
  apply Subtype.ext
  apply Indexed.ext E
  intro i
  change (project E L _).val.coeff i = (project E L _).val.coeff i
  rw [project_coeff, project_coeff]
  split
  · next hi =>
    have hk : (key δ i).val ∈ L := L.add_mem hδ (L.add_mem hi hi)
    have hp : E.component (key δ i) (project E L x) = E.component (key δ i) x :=
      Subtype.ext ((project_coeff E L x (key δ i)).trans (ite_eq_left hk))
    have he : U.read i (h.op (project E L x)) = U.read i (h.op x) := by
      rw [h.read_op, h.read_op, Cell.read, LinearMap.comp_apply, LinearMap.comp_apply, hp]
    exact congrArg Subtype.val (U.injective i he)
  · rfl

end LatticeCut

namespace FaceRegular
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data
open Extension.FaceData Extension.FaceCartan

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)
  (L : AddSubgroup F.P)

abbrev heightPart := LatticeCut.part (cartanFaceFamily d J) L (fun i => d.height i.val)

abbrev degreePart := LatticeCut.part (cartanFaceFamily d J) L (fun i => d.degree i.val)

def heightGrading : Regular.Grading (algebraMap K (sections d J L)) (heightPart d J L) :=
  LatticeCut.grading _ L _ (faceHeightGrading d J)

def degreeGrading : Regular.Grading (algebraMap K (sections d J L)) (degreePart d J L) :=
  LatticeCut.grading _ L _ (faceDegreeGrading d J)

theorem height_connected (red : G.Reductive) : Free.Connected K (heightPart d J L) :=
  LatticeCut.connected _ L _ (faceHeight_connected d J red)

theorem degree_connected (red : G.Reductive) : Free.Connected K (degreePart d J L) :=
  LatticeCut.connected _ L _ (faceDegree_connected d J red)

/-- Use the existing partial-cell trace and top-section reachability. The
existence statement for the full face forgets the weight of each input to the
operator, so we apply its component lemmas to the same concrete operator. -/
theorem sections_exhaustive (red : G.Reductive) (hJ : OppositionStable d J)
    (hLδ : deltaFace d J ∈ L) :
    ∃ f : sections d J L →+ sections d J L,
      Exhaustive (R := ↥(sections d J L)) f ∧ Shift (heightPart d J L) (d.height (deltaFace d J)).toNat f ∧
        Shift (degreePart d J L) (d.degree (deltaFace d J)).toNat f := by
  let := red.domain
  let := cartanFace_domain d red (J := J)
  let : CharP (cartanFace d J) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (cartanFace d J)) 2 (by decide)
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  have h : p.parameters.RootSpaces := rank.ordinary_spaces red hr
  let hc := rank.central
  let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h.support hr p.opposes hJ).1⟩
  let U := partialCell J p h hc hJ
  have hs : U.Stable δ := partialCell_stable J p h hr hc red.smooth hJ
  have hu : U.Full := partialCell_full J p h hr hc red.smooth hJ
  let z := (cartanFaceFamily d J).incl δ
    ⟨G.regular (p.topSection (faceToΛ d J δ)), topSection_mem_face J p δ⟩
  have hz : U.Pure δ z 1 := by
    refine ⟨_, rfl, ?_⟩
    rw [partialCell_res J p h hc hJ (i := δ) (topSection_mem_face J p δ)]
    apply Polar.polynomial_ext
    intro x
    rw [partialChart_at, map_one]
    exact p.topSection_at_upper _ (partialWord_mem_upper p.parameters h J x)
  have ht : Reaches hs.op z := reaches_face_top J p h hr hc red.smooth hJ
  have hex : Exhaustive hs.op := by
    refine ⟨hs.linear, ?_, ?_⟩
    · intro x hx
      obtain ⟨m, _, _, he⟩ := hs.power_of_highest hu hz hx
      exact (ht.pow hs.linear m).pull hs.linear he
    · obtain ⟨a, ha, _, he⟩ := exists_face_trace_one J p h hr hc red.smooth hJ
      obtain ⟨v, hv⟩ := partialCell_pure J p h hc hJ (i := δ) ha
      have hp : U.Pure (key δ 0) v (partialChart p.parameters J a) := by
        simpa only [key, add_zero] using hv
      have hp' := hs.on_pure hp
      rw [he] at hp'
      exact ⟨v, hp'.unique U.unit⟩
  refine ⟨_, LatticeCut.induced_exhaustive _ L hex (LatticeCut.retract_op _ L hs hLδ),
    LatticeCut.induced_shift _ L _ ?_, LatticeCut.induced_shift _ L _ ?_⟩
  · exact hs.shift (fun i j => d.height_add i.val j.val)
      (Int.toNat_of_nonneg (d.height_nonneg (faceToΛ d J δ))).symm
  · exact hs.shift (fun i j => d.degree_add i.val j.val)
      (Int.toNat_of_nonneg (d.degree_nonneg (faceToΛ d J δ))).symm

end FaceRegular
end
end CharTwo.AstraSprint

#print axioms CharTwo.AstraSprint.LatticeCut.induced_exhaustive
#print axioms CharTwo.AstraSprint.LatticeCut.retract_op
#print axioms CharTwo.AstraSprint.FaceRegular.sections_exhaustive
