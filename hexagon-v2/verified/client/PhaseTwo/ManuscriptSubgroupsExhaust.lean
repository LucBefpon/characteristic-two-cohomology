import PhaseTwo.ManuscriptSubgroupsTransfer

/-! # Corollary 10.3, conjugacy over algebraically closed extensions -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Field L] [Algebra K L] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r p : ℕ} {T : G.Torus r} {η : F.Y}

theorem specializes_power {x : G.Point L} {y : G.Point K} (hx : Power p x)
    (h : RingHom.ker x.eval ≤ RingHom.ker y.eval) : Power p y := by
  obtain ⟨n,hn⟩ := hx
  refine ⟨n,Point.ext (AlgHom.ext fun a => ?_)⟩
  let b := (G.generic^(p^n : ℕ)).eval a - (1 : G.Point A).eval a
  have hb : x.eval b = 0 := by
    rw [show b = _ from rfl,map_sub,← Point.extend_eval,← Point.extend_eval,
      map_pow,extend_generic,hn,map_one,sub_self]
  have he : y.eval b = 0 := h hb
  rwa [show b = _ from rfl,map_sub,← Point.extend_eval,← Point.extend_eval,
    map_pow,extend_generic,map_one,sub_eq_zero] at he

theorem image_at {N : AffineGroup K B} (i : N.Hom G)
    (P : Product K A B C) (f : C →ₐ[K] L) :
    Point.extend f (P.image i (AlgHom.id K C)) = P.image i f := by
  rw [← P.image_comp,AlgHom.comp_id]

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem exhaust [IsAlgClosed L] [Fact p.Prime] [CharP K p] (g : Geometry d)
    (x : G.Point L) (hx : Power p x) :
    ∃ (a : G.Point L) (u : (Hull.scheme (F.T.rising d.twiceRho)).Point L),
      a * (Hull.incl (F.T.rising d.twiceRho)).point u * a⁻¹ = x := by
  let U := F.T.rising d.twiceRho
  let i := Hull.incl U
  let P := Product.tensor K A (Hull.Coord U)
  let q := P.image i (AlgHom.id K _)
  let := (Hull.immersion U).finite_type
  let := tensor_finiteType (K := K) (A₁ := A) (A₂ := Hull.Coord U)
  have hs : SmoothConnected G := ⟨g.smooth,g.separating.geometric⟩
  have hl (z : A →ₐ[K] K) (hz : RingHom.ker x.eval ≤ RingHom.ker z) :
      ∃ w, AlgHom.comp w q.eval = z := by
    let y : G.Point K := ⟨z⟩
    obtain ⟨a,ha⟩ := (CrossSection.unipotent_iff p hs g y).mp
      (specializes_power (y := y) hx hz)
    let u := Hull.member U ha
    refine ⟨P.pair a u,?_⟩
    change (Point.extend (P.pair a u) q).eval = y.eval
    rw [show q = _ from rfl,image_at,P.image_pair]
    change (a * (a⁻¹*y*a) * a⁻¹).eval = y.eval
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]
  obtain ⟨v,hv⟩ := transfer q.eval x.eval hl
  refine ⟨P.outer G v,P.inner (Hull.scheme U) v,?_⟩
  change P.image i v = x
  rw [← image_at]
  exact Point.ext hv

end
end PhaseTwo.ManuscriptSubgroups
