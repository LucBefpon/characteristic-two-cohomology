import PhaseTwo.LoopLattice
import PhaseTwo.MinorLaw
import CharTwo.SymbolSchemeTorus

/-!
# The anti-fixed torus loop over the Laurent coordinate algebra

Specialization on the unit torus detects identities over its Laurent
ring. This extends both the involution identity and the principal
minor evaluation to the rational function field.
-/
namespace PhaseTwo.Loop
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Splitting CharTwo.PhaseTwo.AC
open CharTwo.AstraSprint.Levi CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B}
    {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P} {μ : F.Y}

open SplitMap

def line (F : G.Flag) (y : F.Y) : G.Point (Laurent K 1) :=
  F.T.splitMap.hom (Laurent K 1) (fun i => universal K 1 0 ^ y i)

theorem line_at (F : G.Flag) (y : F.Y) (t : TorusPoints K 1) :
    Point.extend (eval K t) (line F y) = F.T.τ (cocharacter y (t 0)) := by
  rw [line,F.T.splitMap.natural,F.T.splitMap_ground]
  apply congrArg F.T.τ
  funext i
  rw [map_zpow]
  exact congrArg (· ^ y i) (congrFun (tuple_eval (K := K) t) 0)

theorem laurent_points {x y : G.Point (Laurent K 1)}
    (h : ∀ t : TorusPoints K 1, Point.extend (eval K t) x = Point.extend (eval K t) y) :
    x = y := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply laurent_ext
  intro t
  exact congrArg (fun g : G.Point K => g.eval a) (h t)

omit [IsAlgClosed K] in
theorem line_conjugate (w : d.Representative) {y : F.Y} (hy : dualW0 d y = -y)
    (t : Kˣ) : w.n⁻¹ * F.T.τ (cocharacter y t) * w.n = (F.T.τ (cocharacter y t))⁻¹ := by
  obtain ⟨s,hs,h⟩ := w.acts (cocharacter y t)
  rw [hs,← map_inv]
  apply congrArg F.T.τ
  apply Lattice.character_separates_points
  intro a
  rw [← h,character_inv,character_pair,character_pair,← pair_dualW0,hy,pair_neg,zpow_neg]

theorem line_involution (w : d.Representative) {y : F.Y} (hy : dualW0 d y = -y) :
    (line F y * base (Laurent K 1) w.n)^2 = 1 := by
  apply laurent_points
  intro t
  rw [map_pow,map_mul,map_one,extend_base,line_at,show base K w.n = w.n from rfl,pow_two]
  have hc := line_conjugate w hy (t 0)
  rw [w.inv] at hc
  rw [mul_assoc,← mul_assoc w.n,hc,mul_inv_cancel]

theorem line_minor (h : Matches ι e) {a : F.P} {f : A} (hf : F.Minor a f)
    {y : FL.Y} {m : ℕ} (he : Lattice.pair (e.symm a) y = (m : ℤ)) :
    (ι.point (line FL (-y))).eval f = (universal K 1 0 : Laurent K 1)^m := by
  apply laurent_ext
  intro t
  have hu : eval K t (universal K 1 0) = (t 0 : K) :=
    congrArg Units.val (congrFun (tuple_eval (K := K) t) 0)
  have hp : Point.extend (eval K t) (ι.point (line FL (-y))) =
      ι.point (Point.extend (eval K t) (line FL (-y))) := rfl
  rw [← Point.extend_eval,hp,line_at,h,hf.on_torus,character_pull,LinearEquiv.coe_coe,
    map_neg,character_pair,neg_pair,pair_neg,neg_neg,he,zpow_natCast,Units.val_pow_eq_pow_val,
    map_pow,hu]

end
end PhaseTwo.Loop
