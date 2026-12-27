import TFBridgeKernel
import PhaseTwo.ManuscriptOrbitLieStabilizer

/-!
# The image for an actual open label

If a Lie orbit closure upstairs is the full scheme preimage of a closed
locus, then every infinitesimal translation in the kernel preserves that
closure. Apply the Lie stabilizer theorem at its marked point and read
off the coefficient of ε. For a spin axis this already detects the
entire multiplicative kernel scheme.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit
open _root_.PhaseTwo.ManuscriptOrbit.LieTranslation
open _root_.PhaseTwo.ManuscriptLate.ConeDescent (values values_pull values_ext one_step)
open Clifford (DualRing epsilon_slope Axis)
open DualTest (epsilon slope)
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B} {p : G.Hom H}
    {red : G.Reductive} {redH : H.Reductive} {y : Null G} {x : Null H}
    {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P}

/-- Scheme preimages are stable under the infinitesimal shifts in the kernel.
The ideal equality is supplied for rank loci by the verified orbit theorem. -/
theorem preimage_lie (hs : Semisimple G) (hc : SimplyConnected G)
    (m : Mark redH red p x y F w) (I : Ideal H.Cone)
    (hI : I.map p.pullN = RingHom.ker (pull red y).toRingHom) :
    LieTranslation.minus p F w = p.tangent.ker := by
  apply le_antisymm minus_kernel
  intro v hv
  have hv' : p.tangent v = 0 := hv
  let D := DualRing K
  let f := pull red y
  let q := (atMark red y D).comp f.rangeRestrict
  obtain ⟨z,hz⟩ := one_step hs hc m.isogeny hv'
    (show (epsilon K)^2 = 0 by rw [sq,DualTest.epsilon_square]) q
  have hzq : z.comp p.pullN = q.comp p.pullN := by
    apply values_ext
    apply LinearMap.ext
    intro b
    rw [values_pull,values_pull,hz,LinearMap.comp_apply,hv',map_zero,map_zero,mul_zero,zero_add]
  have hi : I.map p.pullN ≤ RingHom.ker z.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have hb' : p.pullN b ∈ I.map p.pullN := Ideal.mem_map_of_mem _ hb
    rw [hI] at hb'
    have he : f.rangeRestrict (p.pullN b) = 0 := Subtype.ext hb'
    change (z.comp p.pullN) b = 0
    rw [hzq,AlgHom.comp_apply]
    exact (congrArg (atMark red y D) he).trans (map_zero _)
  rw [hI] at hi
  obtain ⟨q',hq'⟩ := Translation.factors (f := f) (g := z) (fun _ h => hi h)
  let u := values z - values q
  have hu (b : Module.Dual K G.lie) : u b = epsilon K * algebraMap K D (b v) := by
    unfold u
    rw [LinearMap.sub_apply,hz,add_sub_cancel_right]
  have hk : VerticalPoint p u := by
    intro b
    rw [hu,LinearMap.comp_apply,hv',map_zero,map_zero,mul_zero]
  have hcl : OnClosure red y (obs red y (atMark red y D) + u) := by
    refine ⟨q',?_⟩
    change values (q'.comp f.rangeRestrict) = values q + (values z - values q)
    rw [hq',add_comm,sub_add_cancel]
  have ht := ((m.stabilizes hk).mpr hcl).1 (slope K K)
  have e : coeff u (slope K K) = v := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro b
    rw [map_sub,coeff_apply,hu,mul_comm,← Algebra.smul_def,map_smul,epsilon_slope,
      smul_eq_mul,mul_one,sub_self]
  exact e ▸ ht

/-- The particular flag and open representative may be supplied by any
caller. The proof uses the open-cell uniqueness of the released label. -/
theorem open_preimage_lie (hs : Semisimple G) (hc : SimplyConnected G)
    (redH : H.Reductive) (hp : CentralIsogeny p) (d : F.Data) (y : Null G)
    (I : Ideal H.Cone) (hI : I.map p.pullN = RingHom.ker (pull hs.reductive y).toRingHom)
    {g : G.Point K} (hw : F.Implements g w.toLinearMap)
    (ho : OpenCell F (expPoint hs.reductive y).val g) :
    LieTranslation.minus p F w = p.tangent.ker := by
  obtain ⟨b,hb,hi,hopen,t,ht,_⟩ := exists_open_normalizer hs.reductive d _
    (expPoint hs.reductive y).property
  have hcell : OpenCell F (expPoint hs.reductive y).val b := by
    refine ⟨1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨hb,hopen⟩
  have hm : Mark redH hs.reductive p (lieImage p y) y F t :=
    ⟨hp,d,b,ht,by rw [sq]; exact inv_eq_iff_mul_eq_one.mp hi,hopen,hb,rfl⟩
  rw [open_cell_unique hs.reductive d hw ht ho hcell]
  exact preimage_lie hs hc hm I hI

variable {n : ℕ} {alt : Bool}
attribute [local instance] special_finite

/-- For the spin projection pass from the actual Lie stabilizer to the
whole multiplicative kernel via its universal dual-number point. -/
theorem open_image {π : G.Hom (special K n alt)} (a : Axis π)
    (hs : Semisimple G) (hc : SimplyConnected G) (redS : (special K n alt).Reductive)
    (hp : CentralIsogeny π) (d : F.Data) (y : Null G) (I : Ideal (special K n alt).Cone)
    (hI : I.map π.pullN = RingHom.ker (pull hs.reductive y).toRingHom)
    {g : G.Point K} (hw : F.Implements g w.toLinearMap)
    (ho : OpenCell F (expPoint hs.reductive y).val g) :
    RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
      (SchemeKernel.equations π).ideal :=
  (lie_iff w a).mp (open_preimage_lie hs hc redS hp d y I hI hw ho)

#print axioms preimage_lie
#print axioms open_preimage_lie
#print axioms open_image
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
