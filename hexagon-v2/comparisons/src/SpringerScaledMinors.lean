import SpringerDerivedTorus
import PhaseTwo.DerivedCoverPrincipal

/-!
# Integral multiples of fundamental weights before simple connectivity

We only know injectivity of restriction. The Cartan determinant clears
the denominators. We prove proportionality on the lattice before using
normality to divide a further multiple of the chamber determinant.
-/
noncomputable section
namespace SpringerScaledMinors
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open SpringerPinRatios SpringerDerivedTorus
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 100000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} {n : ℕ}

theorem multiple [IsAlgClosed K] (d : F.Data) (hs : d.RootSupport) :
    ∃ n : ℕ, 0 < n ∧ ∀ i : Node d, ∃ a : F.P,
      restriction d a = (n : ℤ) • (Pi.single i 1 : Node d → ℤ) := by
  let m := (cartanMatrix d).det
  have hm : 0 < m^2 := sq_pos_of_ne_zero (det_ne_zero hs)
  have hn : ((m^2).toNat : ℤ) = m^2 := Int.toNat_of_nonneg hm.le
  refine ⟨(m^2).toNat,by omega,fun i => ?_⟩
  rw [hn,sq,mul_smul]
  exact det_smul_mem _

theorem delta {i : Node d}
    (ha : restriction d a = (n : ℤ) • (Pi.single i 1 : Node d → ℤ)) (j : Node d) :
    Lattice.pair a (d.coroot j.val) = if j = i then (n : ℤ) else 0 := by
  have e := congrFun ha j
  simpa only [Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero] using! e

theorem dominant [Infinite K] (g : Geometry d) {i : Node d}
    (ha : restriction d a = (n : ℤ) • (Pi.single i 1 : Node d → ℤ)) : d.Dominant a := by
  apply (g.support.positive.dominant_simple _).mpr
  intro b hb
  rw [delta ha ⟨b,hb⟩]
  split <;> omega

theorem principal_power {x : A} (hx : BigCell.Principal d a x) (n : ℕ) :
    BigCell.Realizes d ((n : ℤ) • a) := by
  refine ⟨x^n,fun u hu t v hv => ?_⟩
  rw [map_pow,hx u hu t v hv,character_smul,zpow_natCast,Units.val_pow_eq_pow_val]

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem proportional (g : Geometry d) (hp : _root_.commutator (G.Point K) = ⊤)
    {i : Node d} (ha : restriction d a = (n : ℤ) • (Pi.single i 1 : Node d → ℤ))
    (V : CrossSection.Highest F) :
    (n : ℤ) • V.mass (V.chamber d a) =
      Lattice.pair (V.mass (V.chamber d a)) (d.coroot i.val) • a := by
  obtain ⟨P⟩ := g.pins
  apply restriction_injective g hp
  funext j
  change Lattice.pair _ (d.coroot j.val) = Lattice.pair _ (d.coroot j.val)
  rw [Lattice.smul_pair,Lattice.smul_pair,delta ha]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl,mul_comm]
  have he : d.metric j.val a = 0 := by
    have h := d.metric_pair (node_root j) a
    rw [delta ha j,ite_eq_right hj,zero_mul,d.metric_symm] at h
    omega
  have hz := V.pairing_zero (V.chamber d a) (P j.val (node_root j)) (node_root j)
    (V.chamber_closed he.ge) (V.chamber_closed (by rw [d.metric_neg,he,neg_zero]))
  rw [hz,ite_eq_right hj,mul_zero,mul_zero]

theorem realize [IsIntegrallyClosed A] (g : Geometry d)
    (hp : _root_.commutator (G.Point K) = ⊤) {i : Node d} (hn : 0 < n)
    (ha : restriction d a = (n : ℤ) • (Pi.single i 1 : Node d → ℤ)) :
    BigCell.Realizes d a := by
  have han : a ≠ 0 := by
    intro h
    have he := delta ha i
    rw [h,zero_pair,ite_eq_left rfl] at he
    omega
  obtain ⟨V,j,hj⟩ := BigCell.carries g.separating d a
  let m := Lattice.pair (V.mass (V.chamber d a)) (d.coroot i.val)
  have he := proportional g hp ha V
  have hm : 0 < m := by
    have h := mul_pos (show (0:ℤ) < n by omega) (V.chamber_positive (d := d) han hj)
    rw [←d.metric_smul,he,d.metric_smul] at h
    exact pos_of_mul_pos_left h (d.metric_nonneg _)
  obtain ⟨f,hf⟩ := V.realize _ (V.chamber_cut (dominant g ha))
  have hm' := principal_power hf n
  rw [he] at hm'
  apply BigCell.saturated g a (show 0 < m.toNat by omega)
  rw [← natCast_zsmul,Int.toNat_of_nonneg hm.le]
  exact hm'

theorem common_minors [IsIntegrallyClosed A] (g : Geometry d)
    (hp : _root_.commutator (G.Point K) = ⊤) :
    ∃ n : ℕ, 0 < n ∧ ∃ (a : Node d → F.P) (f : Node d → A),
      (∀ i, restriction d (a i) = (n : ℤ) • (Pi.single i 1 : Node d → ℤ)) ∧
      ∀ i, BigCell.Principal d (a i) (f i) := by
  obtain ⟨n,hn,h⟩ := multiple d g.support
  choose a ha using h
  choose f hf using fun i => realize g hp hn (ha i)
  exact ⟨n,hn,a,f,ha,hf⟩

#print axioms proportional
#print axioms realize
#print axioms common_minors

end SpringerScaledMinors
