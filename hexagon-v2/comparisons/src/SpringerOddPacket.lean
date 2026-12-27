import SpringerDenseChart
import SpringerScaledMinors
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# A packet with prescribed coroot action in odd characteristic

On a dominant polynomial chart, each individual degree of a root is
bounded by that of its nonzero power. The finite span of the translates
therefore bounds every choice of root, including inseparable powers.
-/
noncomputable section
namespace SpringerOddPacket
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open SpringerPinRatios SpringerScaledMinors SpringerDenseChart
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 100000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : ℕ}

open MvPolynomial in
theorem root_degree (p : MvPolynomial I K) (hn : 0 < n) (i : I) :
    degreeOf i p ≤ degreeOf i (p^n) := by
  rw [degreeOf_eq_natDegree,degreeOf_eq_natDegree,map_pow,map_pow,Polynomial.natDegree_pow]
  exact Nat.le_mul_of_pos_left _ hn

open MvPolynomial in
theorem roots_bounded [Finite I] (φ : A →ₐ[K] MvPolynomial I K) (hi : Function.Injective φ)
    (V : Submodule K A) (hv : Module.Finite K V) (c : A) :
    ∃ W : Submodule K A, Module.Finite K W ∧
      ∀ n : ℕ, 0 < n → ∀ v ∈ V, ∀ r : A, v*c = r^n → r ∈ W := by
  let L := φ.toLinearMap.comp (LinearMap.mulRight K c)
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp hv
  let N := s.sup (fun a => (L a).totalDegree)
  let T := restrictDegree I K N
  let W := T.comap φ.toLinearMap
  have hV : V ≤ T.comap L := by
    rw [←hs]
    apply Submodule.span_le.mpr
    intro x hx
    apply restrictTotalDegree_le_restrictDegree I K N
    exact (mem_restrictTotalDegree _ _ _).mpr (Finset.le_sup (f := fun a => (L a).totalDegree) hx)
  refine ⟨W,?_,?_⟩
  · let j := (φ.toLinearMap.comp W.subtype).codRestrict T (fun w => w.property)
    let : Module.Finite K T := inferInstanceAs (Module.Finite K (restrictDegree I K N))
    exact Module.Finite.of_injective j (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))
  intro n hn v h r he
  have hh : φ (v*c) ∈ T := hV h
  rw [he,map_pow] at hh
  change φ r ∈ restrictDegree I K N
  rw [mem_restrictDegree]
  intro m hm i
  have hdn : degreeOf i (φ r ^ n) ≤ N := degreeOf_le_iff.mpr fun s hs =>
    (mem_restrictDegree _ _ _).mp hh s hs i
  exact degreeOf_le_iff.mp ((root_degree _ hn i).trans hdn) m hm

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem root_bound (g : Geometry d) (hp : _root_.commutator (G.Point K) = ⊤)
    (f : A) (n : ℕ) (hn : 0 < n) :
    ∃ W : Submodule K A, Module.Finite K W ∧
      ∀ (x : G.Point K) (r : A), G.rightPull x f * f^(n-1) = r^n → r ∈ W := by
  obtain ⟨I,hI,φ,hi⟩ := dense_chart g hp
  obtain ⟨W,hW,hw⟩ := roots_bounded φ hi (BigCell.cyclic G f) (BigCell.finite g.separating f)
    (f^(n-1))
  refine ⟨W,hW,fun x r hr => hw n hn _ ?_ r hr⟩
  exact Submodule.subset_span ⟨x,rfl⟩

/-- The scalar lifts of the coroot torus have the positive coordinate
characters. This sign follows from the selected upper and lower halves. -/
theorem packet [NeZero (2 : K)] [IsIntegrallyClosed A] (g : Geometry d)
    (hp : _root_.commutator (G.Point K) = ⊤) :
    ∃ P : Packet G (Node d), ∀ (z : Node d → Kˣ) (i : Node d),
      G.rightPull (scTorusMap d K z) (P.f i) = ((z i : K)^P.n) • P.f i := by
  obtain ⟨n,hn,a,f,ha,hf⟩ := common_minors g hp
  choose W hW hmem using fun i => root_bound g hp (f i) n hn
  have hr (x : G.Point K) (i : Node d) :
      ∃ r, G.rightPull x (f i) * f i^(n-1) = r^n := by
    apply translate_power g hn (hf i) _ x
    intro b hb
    rw [delta (ha i) ⟨b,hb⟩]
    split <;> simp
  have h₁ (i : Node d) : G.ε (f i) = 1 := (hf i).one
  refine ⟨⟨n,hn,f,h₁,hr,W,hW,fun x i => hmem i x⟩,fun z i => ?_⟩
  change G.rightPull (scTorusMap d K z) (f i) = ((z i : K)^n) • f i
  rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,right_torus g (hf i),
    coroot_character,ha,map_zsmul,monomials_single,toMul_zsmul,zpow_natCast,
    Units.val_pow_eq_pow_val]
  rfl

#print axioms roots_bounded
#print axioms root_bound
#print axioms packet

end SpringerOddPacket
