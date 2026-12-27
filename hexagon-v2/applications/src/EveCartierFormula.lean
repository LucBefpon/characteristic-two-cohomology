import EveCartierSource
import EveCartierOpen

/-!
# The Cartier identity in coordinates on the actual open

For dx = a ω the coefficient of y ω in coordinates is y/a.
The released top operator computes the square of the Cartier output
coefficient. The same nonzero constant normalizes every coordinate
system, all opens, and all sections of the specified source.
-/
noncomputable section
namespace EveCartier
open TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge FrobBridge.Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen CharTwo.AffineGroup.Flag
open PhaseTwo.ManuscriptEmbedding PhaseTwo.ManuscriptVolume JointEight
open PhaseTwo.ManuscriptPicard (poly canonical)
open CanonicalOrbit.Commutator
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

section Coordinates
variable {K R ι E : Type} [Field K] [CommRing R] [Algebra K R]
    [Field E] [CharP E 2] {D : E →+ E} {n : ℕ}

/-- Evaluation on the tuple, i.e. the coordinate differential dx₁ ∧ … ∧ dxₙ. -/
def dx (K : Type) [Field K] [Algebra K R] (x : ι → R) : canonical K ι R where
  toFun J := J.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_trace (hD : Vertex.FRegular.FLinear 1 D)
    (f : Frames (squares E) E (symbol (squared D) n))
    {x : Fin n → E} (hx : symbol (squared D) n x ≠ 0)
    {δ : Fin n → E →ₗ[squares E] E} (hδ : Dual x δ) (y : E) :
    top δ (symbol (squared D) n x * y) = (D y)^2 := by
  have hd : Dual x (f.deriv x) := f.chart x hx
  have h : top δ = top (f.deriv x) := hδ.test f.size _ _ fun I =>
    (hδ.top_mono I).trans (hd.top_mono I).symm
  rw [h]
  exact field_trace hD f x hx y

private theorem divide_top (L : E →ₗ[squares E] E) {a b j w z : E}
    (ha : a ≠ 0) (h : a*w = b^2*(j*z)) (y : E) :
    L (w*y/a) = (b/a)^2 * L (j*(z*y)) := by
  have he : w*y/a = (b/a)^2 * (j*(z*y)) := by
    rw [div_pow,div_mul_eq_mul_div]
    apply (div_eq_div_iff ha (pow_ne_zero 2 ha)).mpr
    calc
      w*y*a^2 = a*w*y*a := by ring
      _ = _ := by rw [h];ring
  rw [he]
  exact map_smul L (⟨(b/a)^2,⟨b/a,rfl⟩⟩ : squares E) _

/-- The change of volume is a unit of the original ring. -/
theorem volume_unit {J : poly K ι R} (hJ : Function.Bijective (fun a : R => a • J))
    (ω : canonical K ι R) (hω : Function.Bijective (fun a : R => a • ω)) :
    ∃ t : R, IsUnit t ∧ ∀ x, dx K x = (t * J.val x) • ω := by
  obtain ⟨t,ht⟩ := hω.surjective (CanonicalOrbit.volume hJ)
  change t • ω = _ at ht
  have h : t * ω J = 1 := by
    change (t • ω) J = 1
    rw [ht,CanonicalOrbit.volume_apply]
  refine ⟨t,isUnit_iff_exists_inv.mpr ⟨ω J,h⟩,fun x => ?_⟩
  apply CanonicalOrbit.form_ext hJ
  change J.val x = (t * J.val x) * ω J
  rw [mul_comm t,mul_assoc,h,mul_one]
end Coordinates

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {B : G.Flag} {d : B.Data} {p : d.RootGroups}
    {red : G.Reductive} {u : Untwist K G.T →ₐ[K] A}
    {C : Untwist K G.T →+ Untwist K G.T} {v z : Untwist K G.T}

/-- The coordinate condition used below is available at every prime
of the specified open, for any generator of the canonical module. -/
theorem regular_coordinates (f : Frame p (G.tateUntwist red.smooth) u C v z)
    (q : d.RootGroups) (hn : q.n^2 = 1)
    (ω : canonical K (Fin d.D) (Untwist K G.T))
    (hω : Function.Bijective (fun a : Untwist K G.T => a • ω))
    (P : zariski (charts (tateRoot red hn))) :
    ∃ (x : Fin d.D → Untwist K G.T) (a : Untwist K G.T), dx K x = a • ω ∧ a ∉ P.val.asIdeal := by
  let := tate_char red
  let := PhaseTwo.Trace.finite_untwist_tate red q
  obtain ⟨x,hx⟩ := open_cover (red := red) f q hn P
  obtain ⟨J,hJ,_,_⟩ := volume_basis red f (dimension red d)
  obtain ⟨a,ha⟩ := hω.surjective (dx K x)
  refine ⟨x,a,ha.symm,fun h => hx ?_⟩
  have he : a * ω J = J.val x := DFunLike.congr_fun ha J
  rw [← hJ,← he]
  exact P.val.asIdeal.mul_mem_right _ h

variable (E : Type) [Field E] [CharP E 2] [Algebra K E] [Algebra (Untwist K G.T) E]
    [IsScalarTower K (Untwist K G.T) E] [IsFractionRing (Untwist K G.T) E]

/-- The normalized equation on local sections, allowing any nonzero
scalar multiple of the frame multiplier.
The first top coefficient is the normalization at 1. All dual coordinate
systems are allowed. Their existence is part of the conclusion. -/
theorem cartier_multiple (f : Frame p (G.tateUntwist red.smooth) u C v z)
    (q : d.RootGroups) (hn : q.n^2 = 1) (w₀ : Untwist K G.T)
    (hw : ∃ c : K, c ≠ 0 ∧ w₀ = c • z)
    (m : SourceAndTargets red d (G.tateUntwist red.smooth) (tateRoot red hn) (sectionMap C z)
      (splittingOnly (G.tateUntwist red.smooth)))
    (ω : canonical K (Fin d.D) (Untwist K G.T))
    (hω : Function.Bijective (fun a : Untwist K G.T => a • ω)) :
    let ι := algebraMap (Untwist K G.T) E
    let w := ι w₀
    let U := zariski (charts (tateRoot red hn))
    ∃ b : K, b ≠ 0 ∧ ∀ (x : Fin d.D → Untwist K G.T) a, dx K x = a • ω → a ≠ 0 →
      (∃ δ : Fin d.D → E →ₗ[squares E] E, Dual (ι ∘ x) δ) ∧
      ∀ δ : Fin d.D → E →ₗ[squares E] E, Dual (ι ∘ x) δ →
        top δ (w / ι a) = (algebraMap K E b / ι a)^2 ∧
        ∀ (W : Opens U) (s : (openSpec K U).obj W) (r : W),
          top δ (w * value K E W s r / ι a) =
            (algebraMap K E b * value K E W (sectionsOf (marked m) W s) r / ι a)^2 := by
  intro ι w U
  let R := Untwist K G.T
  let := m.choose
  let := tate_char red
  let := PhaseTwo.Trace.finite_untwist_tate red q
  have hd := dimension red d
  obtain ⟨D,hD⟩ := extend (E := E) f.dual.linear
  obtain ⟨J,hJ,hb,_⟩ := volume_basis red f hd
  obtain ⟨t,ht,htx⟩ := volume_unit hb ω hω
  obtain ⟨c,hc⟩ := tate_unit red t ht
  obtain ⟨e,he,hew⟩ := hw
  have hc₀ : c ≠ 0 := fun h => ht.ne_zero (by rw [hc,h,map_zero])
  obtain ⟨b,hb'⟩ := IsAlgClosed.exists_pow_nat_eq (c*e) (by decide : 0 < 2)
  have hb₀ : b ≠ 0 := fun h => mul_ne_zero hc₀ he (by rw [← hb',h,zero_pow (by decide : 2 ≠ 0)])
  have ho := field_order hD (trace_order red f hd).1
  obtain ⟨L⟩ := field_frames hD.linear ho (Degree.frobenius_rank K E hd)
  refine ⟨b,hb₀,fun x a hax ha => ?_⟩
  have hta : a = t * J.val x := hω.injective (hax.symm.trans (htx x))
  have ha₀ : ι a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr ha
  have hx : J.val x ≠ 0 := fun h => ha (by rw [hta,h,mul_zero])
  have hJx : symbol (squared D) d.D (ι ∘ x) = ι (J.val x) := by
    rw [hJ]
    exact symbol_base hD x
  have hx' : symbol (squared D) d.D (ι ∘ x) ≠ 0 :=
    hJx.trans_ne ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hx)
  refine ⟨⟨_,L.chart _ hx'⟩,fun δ hδ => ?_⟩
  have mul : ι a * w = (algebraMap K E b)^2 * (symbol (squared D) d.D (ι ∘ x) * ι z) := by
    unfold w
    rw [hJx,hta,hew,hc,Algebra.smul_def,map_mul,map_mul,← map_pow,hb',map_mul]
    have tower (k : K) : ι (algebraMap K R k) = algebraMap K E k :=
      (IsScalarTower.algebraMap_apply K R E k).symm
    rw [tower,tower]
    ring
  have h (y : E) : top δ (w*y/ι a) = (algebraMap K E b * D (ι z * y) / ι a)^2 := by
    rw [divide_top _ ha₀ mul,dual_trace hD.linear L hx' hδ,← mul_pow,div_mul_eq_mul_div]
  constructor
  · have h1 : D (ι z) = 1 := (hD.base z).trans (by rw [f.unit,map_one])
    simpa only [mul_one,h1] using h 1
  intro W s r
  rw [h,marked_section m hD W s r]

#print axioms dual_trace
#print axioms volume_unit
#print axioms regular_coordinates
#print axioms cartier_multiple
end EveCartier
end
