import PhaseTwo.ManuscriptOrbitDoubleGeometric

/-!
# The grading used in the order and double Rees rings

The projections on a Lie closure come from the polynomial grading on
the Lie algebra. Restriction from the ambient cohomology respects every
projection, before and after inverse Frobenius twist.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {U : ℤ → R → Prop}

def natural (M : Regular.Grading (algebraMap K R) U) : NatGrading K R where
  proj i := { __ := M.proj i, map_smul' := fun c x => M.smul c i x }
  proj_idem q i x := by
    change M.proj q (M.proj i x) = _
    rw [M.on_pure (M.homogeneous i x)]
    simp only [Int.ofNat_inj]
    rfl
  decompose x := by
    obtain ⟨T,hT⟩ := M.decompose x
    let V := T.filter fun i : ℤ => 0 ≤ i
    refine ⟨V.image Int.toNat,?_⟩
    change ∑ i ∈ V.image Int.toNat, M.proj (i : ℤ) x = x
    have hs : ∑ i ∈ V, M.proj i x = ∑ i ∈ T, M.proj i x := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hn
      have h : ¬ 0 ≤ i := fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
      exact M.positive (by omega) (M.homogeneous i x)
    rw [Finset.sum_image]
    · refine Eq.trans ?_ (hs.trans hT)
      exact Finset.sum_congr rfl fun i hi => by
        rw [Int.toNat_of_nonneg (Finset.mem_filter.mp hi).2]
    intro i hi j hj he
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    omega
  proj_one q := by
    change M.proj q 1 = _
    have h : U 0 1 := by simpa only [map_one] using M.scalar 1
    rw [M.on_pure h]
    simp
  proj_mul r p q x y := by
    change M.proj r (M.proj p x * M.proj q y) = _
    rw [M.on_pure (M.multiply (M.homogeneous p x) (M.homogeneous q y))]
    by_cases h : r = p + q
    · rw [ite_eq_left (by omega),ite_eq_left h]; rfl
    rw [ite_eq_right (by omega),ite_eq_right h]

theorem degree_iff (M : Regular.Grading (algebraMap K R) U) (q : ℕ) (x : R) :
    x ∈ (natural M).degSpace q ↔ U q x :=
  ((natural M).mem_degSpace_iff q x).trans (M.fixed_iff q x)

theorem shift (g : NatGrading K R) (e : R ≃ₐ[K] S) {q : ℕ} {a : R}
    (ha : a ∈ g.degSpace q) :
    (g.constantReesEquiv e (Polynomial.C a)).val = AddMonoidAlgebra.single (-(q : ℤ)) (e a) := by
  obtain ⟨x,rfl⟩ := ha
  rw [g.constantReesEquiv_C]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [g.toReesBase_coeff,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,g.proj_idem]
  split_ifs <;> first | omega | rfl | exact map_zero _

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep

open CharTwo.ExtensionA204.FaceAndDoubleRees

def degree (red : G.Reductive) (x : Null G) :
    Regular.Grading (algebraMap K (lieRing red x)) (firstPart (lieAct red x) (quotient x.property)) :=
  firstGrading red (cone_model red.smooth x.property).equiv (quotient_surjective x.property)
    (closure_homogeneous x.property (scalable red x.property)) (lieU_surj red x)

abbrev ordinary (red : G.Reductive) (x : Null G) := natural (degree red x)
abbrev internal (red : G.Reductive) (x : Null G) := natural (degree red x).untwist

theorem ordinary_space (red : G.Reductive) (x : Null G) (q : ℕ) :
    (ordinary red x).degSpace q = polynomial red x q := by
  ext a
  exact (degree_iff (degree red x) q a).trans (polynomial_iff red x q a).symm

theorem internal_space (red : G.Reductive) (x : Null G) (q : ℕ) :
    (internal red x).degSpace q = Untwist.sub (polynomial red x q) := by
  ext a
  exact (degree_iff (degree red x).untwist q a).trans (polynomial_iff red x q a.val).symm

theorem raw_proj (red : G.Reductive) (x : Null G) (q : ℕ) (a : G.FirstExt) :
    (ordinary red x).proj q (fromExt red x a) =
      fromExt red x ((firstExtNatGrading G).proj q a) := by
  obtain ⟨v,rfl⟩ := G.barExt.surjective a
  change (degree red x).proj q (fromExt red x (G.barExt v)) =
    fromExt red x (G.extInternal.proj q (G.barExt v))
  rw [fromExt_bar,G.ext_projection,fromExt_bar]
  exact proj_map G.internalGrading (cupL red x) (degree red x)
    (restrictCup_pure (cone_model red.smooth x.property).equiv red) q v

theorem internal_proj (red : G.Reductive) (x : Null G) (q : ℕ) (a : G.FirstExt) :
    (internal red x).proj q (Untwist.of K _ (fromExt red x a)) =
      Untwist.of K _ (fromExt red x ((firstExtNatGrading G).proj q a)) :=
  congrArg (Untwist.of K _) (raw_proj red x q a)

end PhaseTwo.ManuscriptOrbit.Double
