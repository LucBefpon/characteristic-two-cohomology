import SpringerCocycleTranslate

/-!
# The regular scalar cocycle across a simple reflection

On a nonzero simple coordinate the signed Gauss identity moves the
reflection to the left. The remaining wall radical contributes zero by
contraction. The discrepancy is independent of the nonzero coordinate
by torus conjugation. Polynomial interpolation removes the exclusion.
-/
noncomputable section
namespace SpringerCocycle
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open SpringerPinRatios
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : A} {i : F.P}
    {c : G.Point K → G.Point K → K} {l u v w v' m n : G.Point K}

theorem cancel_radical (h : Regular c) (he : u*n = m*w) (hf : v*n = n*v')
    (hu : c u v = 0) (hw : c w v' = 0) (hv : c v n = 0) (hv' : c n v' = 0) :
    c m (w*v') - c (u*v) n = c m w - c u n := by
  have e := h.law m w v'
  have f := h.law u n v'
  have g := h.law u v n
  rw [hw] at e
  rw [he,hv'] at f
  rw [hu,hf,hv] at g
  linear_combination -e + f - g

def cost (c : G.Point K → G.Point K → K) (q : Pin d i) :=
  c (q.minus.u 1) (q.plus.u 1)⁻¹ - c (q.plus.u 1) q.n

variable [IsAlgClosed K]

theorem cost_constant (h : Normalized F.T c) (hi : i ∈ d.roots) (q : Pin d i) (s : Kˣ) :
    c (q.minus.u (↑(s⁻¹) : K))
      ((q.plus.u s)⁻¹ * F.T.τ (cocharacter (d.coroot i) s)) -
    c (q.plus.u s) q.n = cost c q := by
  obtain ⟨t,ht⟩ := root_value hi s
  have e := h.conjugate t (q.plus.u 1) q.n
  rw [q.plus.scales,q.conjugate,h.outer_right,ht,mul_one] at e
  have f := h.conjugate t (q.minus.u 1) (q.plus.u 1)⁻¹
  have inv : F.T.τ t * (q.plus.u 1)⁻¹ * (F.T.τ t)⁻¹ =
      (F.T.τ t * q.plus.u 1 * (F.T.τ t)⁻¹)⁻¹ := by group
  rw [inv,q.minus.scales,q.plus.scales,character_neg,ht,mul_one,mul_one] at f
  rw [h.outer_right,f,e,cost]

variable [Algebra.FiniteType K A] [IsDomain A]

theorem Chart.across (C : Chart d c a b) (g : Geometry d) (h : Normalized F.T c)
    (hi : i ∈ d.roots) (hs : i ∈ simpleRoots d.roots) (q : Pin d i)
    (hl : l ∈ F.T.half (-d.twiceRho)) (s : Kˣ) (hv : v ∈ F.T.rising (wallLine d i)) :
    At c a b q.n (cost c q) (l * (q.plus.u s * v)) := by
  let t := cocharacter (d.coroot i) s
  let m := q.minus.u (↑(s⁻¹) : K)
  let w := (q.plus.u s)⁻¹ * F.T.τ t
  let v' := q.n⁻¹ * v * q.n
  let U := F.T.half d.twiceRho
  have ht : cocharacter (d.coroot i) s⁻¹ = t⁻¹ := funext fun _ => inv_zpow _ _
  have he : q.plus.u s * q.n = m*w := by
    unfold m w
    rw [q.gauss,inv_inv,ht,map_inv,←mul_assoc,mul_inv_cancel_right,inv_mul_cancel_right]
  have hf : v*q.n = q.n*v' := by unfold v'; group
  have hn : F.LineFixed (wallLine d i) q.n := by
    rw [q.word]
    have e := on_wall g hs
    exact ((q.plus.line_fixed e _).mul (q.minus.line_fixed
      (by rw [neg_pair,e,neg_zero]) _)).mul (q.plus.line_fixed e _)
  have hv' : v' ∈ F.T.rising (wallLine d i) := by
    simpa only [inv_inv] using preserves (Bruhat.through_wall g hs q) hv
  have hu : q.plus.u s ∈ U := F.T.rising_half _ (upper_le g (upper_parameter d hi q.plus _))
  have hm : m ∈ F.T.half (-d.twiceRho) :=
    F.T.rising_half _ (lower_le g (BigCell.lower_parameter d hi q.minus _))
  have hw : w ∈ U := U.mul_mem (U.inv_mem hu) (F.T.torus_half _ ⟨_,rfl⟩)
  have hvu : v ∈ U := F.T.rising_half _ (parabolic_le g (ManuscriptBound.root_rank g) hs hv)
  have hvu' : v' ∈ U := F.T.rising_half _ (parabolic_le g (ManuscriptBound.root_rank g) hs hv')
  apply C.at h hl (U.mul_mem hu hvu) hm (U.mul_mem hw hvu')
  · rw [mul_assoc,hf,←mul_assoc,he,mul_assoc]
  exact (cancel_radical h.toRegular he hf (h.half hu hvu) (h.half hw hvu')
    (h.fixed hv hn).1 (h.fixed hv' hn).2).trans (cost_constant h hi q s)

theorem Chart.reflection (C : Chart d c a b) (g : Geometry d) (h : Normalized F.T c)
    (hi : i ∈ d.roots) (hs : i ∈ simpleRoots d.roots) (q : Pin d i) :
    Good c a b q.n (cost c q) := by
  apply of_dense h.toRegular
  intro f hf
  apply BigCell.dense g
  intro l hl t u hu
  obtain ⟨ch⟩ := oppositeCharts g (ManuscriptBound.root_rank g)
  obtain ⟨s,y,hy,rfl⟩ := Bruhat.split (i := ⟨i,hi⟩) g ch hs q (upper_le g hu)
  obtain ⟨P,hP⟩ := q.plus.regular (G.rightPull y (G.regularL (l * F.T.τ t)⁻¹ f))
  have hp (r : K) : P.eval r = (l * F.T.τ t * (q.plus.u r * y)).eval f := by
    rw [hP,eval_translate,← G.regular_apply,G.regular_left,inv_inv,G.regular_apply]
  have hlt := (F.T.half (-d.twiceRho)).mul_mem (F.T.rising_half _ (lower_le g hl))
    (F.T.torus_half _ ⟨t,rfl⟩)
  have e : P = 0 := by
    apply poly_units_ext
    intro z
    rw [hp,Polynomial.eval_zero]
    exact hf _ (C.across g h hi hs q hlt z hy)
  rw [←hp,e,Polynomial.eval_zero]

theorem Chart.all (C : Chart d c a b) (g : Geometry d) (h : Normalized F.T c)
    (y : G.Point K) : ∃ i : K, Good c a b y i := by
  obtain ⟨P⟩ := g.pins
  let H := translations h G.separating_of_reduced a C.nonzero
  exact Bruhat.simple_generate g P H (fun _ hy => ⟨0,C.upper g h hy⟩)
    (fun i hi hs => ⟨_,C.reflection g h hi hs (P i hi)⟩) y

#print axioms cost_constant
#print axioms Chart.across
#print axioms Chart.all

end SpringerCocycle
