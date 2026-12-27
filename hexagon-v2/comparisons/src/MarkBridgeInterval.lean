import MarkBridgeSeries
import SchemeMarkedOpen
import PhaseTwo.ManuscriptIntervalPresented

/-!
# One witness of the marked interval comparison

The fixed constructor keeps both principal-open maps verbatim. A comparison
also remembers the two specified ambient marks, before composing with the
closed restrictions. The local and completed squares are conclusions.
-/
namespace MarkBridge
noncomputable section
open CharTwo.OrbitOpen CharTwo.ExtensionA204.IntegrationDischarge
open PhaseTwo.Chart PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open PhaseTwo.Multiplicity PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.ManuscriptInterval PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open SchemeMarked
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 90000

variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T}
    {u : A →ₐ[K] K} {x : B →ₐ[K] K} {w : S →ₐ[K] K} {y : T →ₐ[K] K}
    {n : ℕ}

section Open
variable {a : A} {d : S} {v : Localization.Away d →ₐ[K] K}
    {F : Localization.Away a →ₐ[K] Localization.Away d}

/-- A map on local rings, characterized over a specified chart, including
the original certificate and the marked point on its product open. -/
structure Induced (u : A →ₐ[K] K) (w : S →ₐ[K] K)
    (v : Localization.Away d →ₐ[K] K) (F : Localization.Away a →ₐ[K] Localization.Away d) where
  ha : u a ≠ 0
  hd : w d ≠ 0
  over : v.comp (loc K d) = w
  mark : (v.comp F).comp (loc K a) = u
  cert : Certificate F
  fppf : Fppf F.toRingHom
  jac : letI := F.toRingHom.toAlgebra
        Jacobian (Localization.Away a) (Localization.Away d)
  arrow : Arrow (Germ.eval u) (Germ.eval w)
  localHom : IsLocalHom arrow.f.toRingHom
  equation : arrow.f.comp (awayGerm u ha) = (awayGerm w hd).comp F
  unique : ∀ L : Stalk u →ₐ[K] Stalk w,
    L.comp (awayGerm u ha) = (awayGerm w hd).comp F → L = arrow.f

def induce (ha : u a ≠ 0) (hd : w d ≠ 0) (hv : v.comp (loc K d) = w)
    (hm : (v.comp F).comp (loc K a) = u) (hc : Certificate F) (hf : Fppf F.toRingHom)
    (hj : letI := F.toRingHom.toAlgebra
          Jacobian (Localization.Away a) (Localization.Away d)) : Induced u w v F :=
  let h := chart_germ ha hd hv hm hc
  ⟨ha, hd, hv, hm, hc, hf, hj, h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

theorem Induced.model (L : Induced u w v F) : SchemeModelAt u w :=
  ⟨a, d, v, F, L.ha, L.hd, L.over, L.mark, L.cert, L.fppf, L.jac⟩

theorem Induced.stalk (L : Induced u w v F) :
    (germMap F (q := v) rfl).comp (openStalk L.ha L.mark).toAlgHom =
      (openStalk L.hd L.over).toAlgHom.comp L.arrow.f :=
  chart_stalk_square L.ha L.hd L.over L.mark _ L.equation

theorem Induced.marked_open (L : Induced u w v F) :
    chartSpec F (openMark w L.hd) = openMark u L.ha :=
  chartSpec_mark L.ha L.hd L.over L.mark

theorem Induced.cover [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K S]
    (L : Induced u w v F) :
    Continuous (chartSpec F) ∧ IsOpenMap (chartSpec F) ∧ Function.Surjective (chartSpec F) :=
  chartSpec_open L.cert L.fppf

end Open

/-- These are the two maps occurring in Principal, together with their
unique arrows. In particular the ambient point on the product open is
obtained from the closed point z by restricting along the very same q. -/
structure Comparison (p : A →ₐ[K] B) (q : S →ₐ[K] T) (x : B →ₐ[K] K) (y : T →ₐ[K] K)
    (u : A →ₐ[K] K) (w : S →ₐ[K] K) (n : ℕ) where
  onto : Function.Surjective p
  polyOnto : Function.Surjective (MvPolynomial.mapAlgHom (σ := Fin n) q)
  left : x.comp p = u
  right : y.comp q = w
  a : A
  d : MvPolynomial (Fin n) S
  z : Localization.Away (MvPolynomial.mapAlgHom q d) →ₐ[K] K
  F : Localization.Away a →ₐ[K] Localization.Away d
  H : Localization.Away (p a) →ₐ[K] Localization.Away (MvPolynomial.mapAlgHom q d)
  square : Cartesian F (restrictOpen p a) H (restrictOpen (MvPolynomial.mapAlgHom q) d)
  ambient : Induced u (origin w n) (z.comp (restrictOpen (MvPolynomial.mapAlgHom q) d)) F
  closed : Induced x (origin y n) z H

/-- Work with *given* chart maps and mark. No choice of a second chart
occurs. The input is the data unpacked once from AtMarks and Principal. -/
def fixed (hp : Function.Surjective p)
    (hq : Function.Surjective (MvPolynomial.mapAlgHom (σ := Fin n) q))
    (hu : x.comp p = u) (hw : y.comp q = w)
    {a : A} {d : MvPolynomial (Fin n) S}
    {z : Localization.Away (MvPolynomial.mapAlgHom q d) →ₐ[K] K}
    {F : Localization.Away a →ₐ[K] Localization.Away d}
    {H : Localization.Away (p a) →ₐ[K] Localization.Away (MvPolynomial.mapAlgHom q d)}
    (hx : x (p a) ≠ 0) (hy : origin y n (MvPolynomial.mapAlgHom q d) ≠ 0)
    (hz : z.comp (loc K (MvPolynomial.mapAlgHom q d)) = origin y n)
    (hm : (z.comp H).comp (loc K (p a)) = x)
    (sq : Cartesian F (restrictOpen p a) H (restrictOpen (MvPolynomial.mapAlgHom q) d))
    (hc : Certificate F) (hf : Fppf F.toRingHom)
    (hj : letI := F.toRingHom.toAlgebra
          Jacobian (Localization.Away a) (Localization.Away d))
    (hc' : Certificate H) (hf' : Fppf H.toRingHom)
    (hj' : letI := H.toRingHom.toAlgebra
           Jacobian (Localization.Away (p a)) (Localization.Away (MvPolynomial.mapAlgHom q d))) :
    Comparison p q x y u w n := by
  have ha : u a ≠ 0 := by rw [← hu]; exact hx
  have hd : origin w n d ≠ 0 := by rw [← poly_mark hw n]; exact hy
  have hw' : (z.comp (restrictOpen (MvPolynomial.mapAlgHom q) d)).comp (loc K d) =
      origin w n := by
    rw [AlgHom.comp_assoc, restrictOpen_loc, ← AlgHom.comp_assoc, hz, poly_mark hw n]
  have hu' : ((z.comp (restrictOpen (MvPolynomial.mapAlgHom q) d)).comp F).comp (loc K a) =
      u := by
    rw [AlgHom.comp_assoc z, ← sq.square, ← AlgHom.comp_assoc, AlgHom.comp_assoc,
      restrictOpen_loc, ← AlgHom.comp_assoc, hm, hu]
  exact ⟨hp, hq, hu, hw, a, d, z, F, H, sq, induce ha hd hw' hu' hc hf hj,
    induce hx hy hz hm hc' hf' hj'⟩

theorem atMarks (h : AtMarks p q x y u w n) : Nonempty (Comparison p q x y u w n) := by
  obtain ⟨hp, hq, hu, hw, ⟨a, d, z, F, H, hx, hy, hz, hm, sq, hc, hf, hj, hc', hf', hj'⟩, _⟩ := h
  exact ⟨fixed hp hq hu hw hx hy hz hm sq hc hf hj hc' hf' hj'⟩

namespace Comparison
variable (L : Comparison p q x y u w n)

include L in
theorem toAtMarks : AtMarks p q x y u w n :=
  ⟨L.onto, L.polyOnto, L.left, L.right,
    ⟨L.a, L.d, L.z, L.F, L.H, L.closed.ha, L.closed.hd, L.closed.over, L.closed.mark, L.square,
      L.ambient.cert, L.ambient.fppf, L.ambient.jac, L.closed.cert, L.closed.fppf, L.closed.jac⟩,
    L.ambient.model, L.closed.model⟩

/-- Commutation on all primes of the actual basic opens, before taking germs. -/
theorem spectra :
    chartSpec L.F ∘ chartSpec (restrictOpen (MvPolynomial.mapAlgHom q) L.d) =
      chartSpec (restrictOpen p L.a) ∘ chartSpec L.H := by
  funext P
  obtain ⟨R, rfl⟩ := (SchemeMarked.principal (MvPolynomial.mapAlgHom q L.d)).surjective P
  simp only [Function.comp_apply, chartSpec_apply]
  apply congrArg (SchemeMarked.principal L.a)
  change PrimeSpectrum.comap ((restrictOpen (MvPolynomial.mapAlgHom q) L.d).comp L.F).toRingHom R =
    PrimeSpectrum.comap (L.H.comp (restrictOpen p L.a)).toRingHom R
  rw [L.square.square]

theorem germs :
    Cartesian L.ambient.arrow.f (germMap p L.left) L.closed.arrow.f
      (germMap (MvPolynomial.mapAlgHom q) (poly_mark L.right n)) :=
  local_cartesian L.polyOnto L.left (poly_mark L.right n) L.ambient.ha L.ambient.hd
    L.closed.ha L.closed.hd L.square L.ambient.equation L.closed.equation

theorem completions :
    Cartesian (Formal.iso L.ambient.arrow).toAlgHom (completedMap L.left)
      (Formal.iso L.closed.arrow).toAlgHom (completedMap (poly_mark L.right n)) :=
  completion_cartesian L.left (poly_mark L.right n) L.germs.square

theorem adic (b : AtCompletion u) :
    adicAlong L.closed.arrow (adicMap L.left b) =
      adicMap (poly_mark L.right n) (adicAlong L.ambient.arrow b) :=
  adic_square L.left (poly_mark L.right n) L.germs.square b

theorem products :
    Cartesian (productIso L.ambient.arrow).toAlgHom (completedMap L.left)
      (productIso L.closed.arrow).toAlgHom (MvPowerSeries.mapAlgHom (completedMap L.right)) :=
  product_cartesian L.left L.right L.germs.square

theorem productsAdic (b : AtCompletion u) :
    productAdic L.closed.arrow (adicMap L.left b) =
      MvPowerSeries.mapAlgHom (completedMap L.right) (productAdic L.ambient.arrow b) :=
  productAdic_square L.left L.right L.germs.square b

theorem kernel (b : Completed u) :
    b ∈ RingHom.ker (completedMap L.left) ↔
      ∀ d, MvPowerSeries.coeff d (productIso L.ambient.arrow b) ∈
        RingHom.ker (completedMap L.right) :=
  product_kernel L.left L.right L.germs.square b

end Comparison
end
end MarkBridge

#print axioms MarkBridge.Induced
#print axioms MarkBridge.induce
#print axioms MarkBridge.Induced.model
#print axioms MarkBridge.Induced.stalk
#print axioms MarkBridge.Induced.marked_open
#print axioms MarkBridge.Induced.cover
#print axioms MarkBridge.Comparison
#print axioms MarkBridge.fixed
#print axioms MarkBridge.atMarks
#print axioms MarkBridge.Comparison.toAtMarks
#print axioms MarkBridge.Comparison.spectra
#print axioms MarkBridge.Comparison.germs
#print axioms MarkBridge.Comparison.completions
#print axioms MarkBridge.Comparison.adic
#print axioms MarkBridge.Comparison.products
#print axioms MarkBridge.Comparison.productsAdic
#print axioms MarkBridge.Comparison.kernel
