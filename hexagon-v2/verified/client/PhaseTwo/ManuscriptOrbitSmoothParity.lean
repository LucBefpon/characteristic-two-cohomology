import PhaseTwo.ManuscriptOrbitModelsAll

/-!
# The two parity tests in Corollary 9.5

The dual of the fixed character inclusion is surjective. Its kernel
is the inverted cocharacter lattice. Thus the two printed tests on G
are ordinary divisibility by two in the two residual groups.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity

variable {M : AffineGroup K B} {Q : AffineGroup K C} {D : M.Flag} {dM : D.Data}
    {V : Q.Flag} {dQ : V.Data} {j : V.P →ₗ[ℤ] F.P} {e : M.Hom G}
    {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}

def RootsEven (d : F.Data) : Prop :=
  ∀ a ∈ d.roots, ∃ x : F.P, a = (2 : ℤ) • x

def CorootsEven (d : F.Data) : Prop :=
  ∀ a ∈ d.roots, ∃ x : F.Y, d.coroot a = (2 : ℤ) • x

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem spectrum_criterion (p : Plus F w n hρ) (b : FixedBase d w e dM ρ) :
    SpectrumSmoothCriterion d w ↔ RootsEven dM := by
  constructor
  · intro ht a ha
    obtain ⟨c,hc,hf,rfl⟩ := (b.positive a).mp ha
    obtain ⟨x,u,hu,he⟩ := ht c
      (Finset.mem_filter.mpr ⟨(d.mem_signedRoots _).mpr (.inl hc),hf⟩)
    refine ⟨ρ x,?_⟩
    rw [he,map_add,map_smul,(p.kernel _).mpr ((mem_antiFixed _ _).mp hu),add_zero]
  intro ht a ha
  obtain ⟨hsig,hf⟩ := Finset.mem_filter.mp ha
  have hh : ∃ z : D.P, ρ a = (2 : ℤ) • z := by
    rcases (d.mem_signedRoots _).mp hsig with h | h
    · exact ht _ ((b.positive _).mpr ⟨a,h,hf,rfl⟩)
    obtain ⟨z,hz⟩ := ht _ ((b.positive _).mpr ⟨-a,h,by rw [map_neg,hf],rfl⟩)
    exact ⟨-z,by rw [smul_neg,← hz,map_neg,neg_neg]⟩
  obtain ⟨z,hz⟩ := hh
  obtain ⟨x,rfl⟩ := hρ z
  refine ⟨x,a - (2 : ℤ) • x,(mem_antiFixed _ _).mpr ((p.kernel _).mp ?_),by abel⟩
  rw [map_sub,map_smul,hz,sub_self]

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem dual_onto (h : Anti F w n hs) (pr : Projected d w dQ j) :
    Function.Surjective (torusDual j) := by
  obtain ⟨k,hk⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let f := LinearMap.id - k.comp π
  have hf (a) : f a ∈ LinearMap.range j := by
    apply (pr.image _).mpr
    apply (h.kernel _).mp
    change π (a - k (π a)) = 0
    rw [map_sub,show π (k (π a)) = π a from LinearMap.congr_fun hk _,sub_self]
  let e := LinearEquiv.ofInjective j pr.injective
  let q := e.symm.toLinearMap.comp (f.codRestrict _ hf)
  have hj (a : V.P) : q (j a) = a := by
    apply e.injective
    change e (e.symm ⟨f (j a),_⟩) = _
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change j a - k (π (j a)) = j a
    rw [(h.kernel _).mpr (pr.fixed _),map_zero,sub_zero]
  intro x
  refine ⟨dualMap q x,dual_ext ?_⟩
  intro a
  rw [torusDual_apply,dual_pair,dual_pair,hj]

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem dual_kernel (hw : Function.Involutive w) (pr : Projected d w dQ j) (x : F.Y) :
    torusDual j x = 0 ↔ x ∈ antiFixedCochar w := by
  rw [mem_antiFixedCochar]
  constructor
  · intro h
    apply dual_ext
    intro a
    obtain ⟨b,hb⟩ := (pr.image (w a + a)).mpr (by rw [map_add,hw,add_comm])
    have he := congrArg (Lattice.pair b) h
    rw [torusDual_apply,dual_pair,hb,add_pair,pair_zero] at he
    rw [pair_dualEnd,LinearEquiv.coe_coe,CharTwo.Extension.WeylInvolutions.pair_neg (F := F)]
    omega
  intro h
  apply dual_ext
  intro b
  have he := congrArg (Lattice.pair (j b)) h
  rw [pair_dualEnd,LinearEquiv.coe_coe,pr.fixed,CharTwo.Extension.WeylInvolutions.pair_neg (F := F)] at he
  rw [torusDual_apply,dual_pair,pair_zero]
  omega

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem variety_criterion (h : Anti F w n hs) (hw : Function.Involutive w)
    (sig : d.Signed) (pr : Projected d w dQ j) :
    VarietySmoothCriterion d w ↔ CorootsEven dQ := by
  have hp (b) (hb : b ∈ dQ.roots) : torusDual j (d.coroot (j b)) = dQ.coroot b := by
    apply dual_ext
    intro a
    rw [torusDual_apply,dual_pair,pr.pair _ hb]
  constructor
  · intro ht b hb
    have hj := (pr.positive _).mp hb
    obtain ⟨y,u,hu,he⟩ := ht (j b)
      (Finset.mem_filter.mpr ⟨(d.mem_signedRoots _).mpr (.inl hj),pr.fixed _⟩)
    rw [signedCoroot_of_mem_roots d hj] at he
    refine ⟨torusDual j y,?_⟩
    rw [← hp _ hb,he,map_add,map_smul,(dual_kernel hw pr _).mpr hu,add_zero]
  intro ht a ha
  rw [← pr.roots] at ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  have hh : ∃ z : V.Y, torusDual j (signedCoroot d (j b)) = (2 : ℤ) • z := by
    rcases (dQ.mem_signedRoots _).mp hb with h' | h'
    · rw [signedCoroot_of_mem_roots d ((pr.positive _).mp h'),hp _ h']
      exact ht _ h'
    have hj := (pr.positive _).mp h'
    rw [map_neg] at hj
    obtain ⟨z,hz⟩ := ht _ h'
    exact ⟨-z,by rw [signedCoroot_of_neg_mem_roots sig hj,map_neg,← map_neg j,
      hp _ h',hz,smul_neg]⟩
  obtain ⟨z,hz⟩ := hh
  obtain ⟨x,rfl⟩ := dual_onto h pr z
  refine ⟨x,signedCoroot d (j b) - (2 : ℤ) • x,(dual_kernel hw pr _).mp ?_,by abel⟩
  rw [map_sub,map_smul,hz,sub_self]

end PhaseTwo.ManuscriptOrbit.Smooth
