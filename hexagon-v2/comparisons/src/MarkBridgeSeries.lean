import MarkBridgeCompletion

/-!
# Restricting the fixed product coordinates

Apply the residual restriction to each coefficient. The polynomial and
power-series variables on both sides have exactly the same index type.
-/
namespace MarkBridge
noncomputable section
open CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open SchemeMarked
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T}
    {u : A →ₐ[K] K} {x : B →ₐ[K] K} {w : S →ₐ[K] K} {y : T →ₐ[K] K}
    {n : ℕ}

theorem poly_mark (hw : y.comp q = w) (n : ℕ) :
    (origin y n).comp (MvPolynomial.mapAlgHom q) = origin w n := by
  rw [PhaseTwo.Rep.origin_map, hw]

/-- Naturality of the release's power series expansion for the polynomial
lift. A representative at order r + deg d suffices for coefficient d to
order r. No simultaneous lift of the entire completed element is needed. -/
theorem series_coeff (hw : y.comp q = w) (b : completion (origin w n)) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (Formal.seriesIso y n (Formal.pull (poly_mark hw n) b)) =
      Formal.pull hw (MvPowerSeries.coeff d (Formal.seriesIso w n b)) := by
  apply Formal.ext_jet
  intro r
  let t := r + d.degree
  let a := Formal.reprAt b t
  have ha : jet (origin w n) t a = b.val t := Formal.reprAt_jet b t
  have hb : jet (origin y n) t (MvPolynomial.mapAlgHom q a) =
      (Formal.pull (poly_mark hw n) b).val t :=
    (Formal.jets_apply (poly_mark hw n) t a).symm.trans
      (congrArg (Formal.jets (poly_mark hw n) t) ha)
  change projectJet y r (MvPowerSeries.coeff d
    (Formal.expand (Formal.pull (poly_mark hw n) b))) =
      projectJet y r (Formal.pull hw (MvPowerSeries.coeff d (Formal.expand b)))
  rw [Formal.expand_coeff hb d r le_rfl, Formal.pull_project,
    Formal.expand_coeff ha d r le_rfl, Formal.jets_apply,
    MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map]
  rfl

theorem inverse_local_natural (hu : x.comp p = u) (b : Completed u) :
    (Formal.localIso x).symm (completedMap hu b) =
      Formal.pull hu ((Formal.localIso u).symm b) := by
  apply (Formal.localIso x).injective
  rw [AlgEquiv.apply_symm_apply, Formal.localIso_natural, AlgEquiv.apply_symm_apply]

variable {U : Arrow (Germ.eval u) (Germ.eval (origin w n))}
    {V : Arrow (Germ.eval x) (Germ.eval (origin y n))}

/-- The actual productIso's of the two induced arrows agree over the
completed residual map, coefficient by coefficient. -/
theorem product_coeff (hu : x.comp p = u) (hw : y.comp q = w)
    (h : V.f.comp (germMap p hu) =
      (germMap (MvPolynomial.mapAlgHom q) (poly_mark hw n)).comp U.f)
    (b : Completed u) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (productIso V (completedMap hu b)) =
      completedMap hw (MvPowerSeries.coeff d (productIso U b)) := by
  simp only [productIso, AlgEquiv.trans_apply, coeff_powerCoeffs]
  rw [completion_square hu (poly_mark hw n) h, inverse_local_natural, series_coeff,
    Formal.localIso_natural]

theorem product_cartesian (hu : x.comp p = u) (hw : y.comp q = w)
    (h : V.f.comp (germMap p hu) =
      (germMap (MvPolynomial.mapAlgHom q) (poly_mark hw n)).comp U.f) :
    Cartesian (productIso U).toAlgHom (completedMap hu)
      (productIso V).toAlgHom (MvPowerSeries.mapAlgHom (completedMap hw)) := by
  apply cartesian_equivs
  intro b
  apply MvPowerSeries.ext
  exact product_coeff hu hw h b

theorem productAdic_square (hu : x.comp p = u) (hw : y.comp q = w)
    (h : V.f.comp (germMap p hu) =
      (germMap (MvPolynomial.mapAlgHom q) (poly_mark hw n)).comp U.f)
    (b : AtCompletion u) :
    productAdic V (adicMap hu b) = MvPowerSeries.mapAlgHom (completedMap hw) (productAdic U b) := by
  change productIso V (localAdic x (adicMap hu b)) = _
  rw [adicMap_apply]
  exact DFunLike.congr_fun (product_cartesian hu hw h).square (localAdic u b)

/-- Equality in the restricted completion is detected before restriction
by the kernel on each residual coefficient. -/
theorem product_kernel (hu : x.comp p = u) (hw : y.comp q = w)
    (h : V.f.comp (germMap p hu) =
      (germMap (MvPolynomial.mapAlgHom q) (poly_mark hw n)).comp U.f)
    (b : Completed u) :
    b ∈ RingHom.ker (completedMap hu) ↔
      ∀ d, MvPowerSeries.coeff d (productIso U b) ∈ RingHom.ker (completedMap hw) := by
  simp only [RingHom.mem_ker, ← product_coeff hu hw h]
  constructor
  · intro hb d
    rw [hb, map_zero, map_zero]
  intro hb
  apply (productIso V).injective
  rw [map_zero]
  apply MvPowerSeries.ext
  intro d
  rw [hb, map_zero]

end
end MarkBridge

#print axioms MarkBridge.poly_mark
#print axioms MarkBridge.series_coeff
#print axioms MarkBridge.inverse_local_natural
#print axioms MarkBridge.product_coeff
#print axioms MarkBridge.product_cartesian
#print axioms MarkBridge.productAdic_square
#print axioms MarkBridge.product_kernel
