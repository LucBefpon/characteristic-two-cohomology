import PhaseTwo.LoopCurve
import PhaseTwo.LoopPower

/-!
# Contraction paths for torus loops

Two involutions differing by a torus element yield a path from that
torus element to one. The ambient scheme may be any affine scheme
receiving a map from the Levi involutions over the ambient group.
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

open Polynomial
open CharTwo.ExtensionA204.ChowObstruction

def Joined (ι : L.Hom G) : Prop :=
  ∀ x y : L.Point (Rational K), x^2 = 1 → y^2 = 1 →
    ∃ z : G.Point (Rational K)[X],
      Point.extend (Parity.evaluate K (0 : Rational K)) z = ι.point x ∧
      Point.extend (Parity.evaluate K (1 : Rational K)) z = ι.point y

omit [IsAlgClosed K] in
theorem joined_of_contraction {S : Type} [CommRing S] [Algebra K S]
    (i : A →ₐ[K] S) (j : S →ₐ[K] L.Involutions)
    (hj : j.comp i = (Inversion.restrict L.σ).comp ι.pull)
    (hc : A1Contractible K S) : Joined ι := by
  intro x y hx hy
  let lift (z : L.Point (Rational K)) (hz : z^2 = 1) :=
    (L.involutionPoints.symm ⟨z,hz⟩).comp j
  have he (z : L.Point (Rational K)) (hz : z^2 = 1) : (lift z hz).comp i = (ι.point z).eval := by
    change (L.involutionPoints.symm ⟨z,hz⟩).comp (j.comp i) = _
    rw [hj]
    rfl
  obtain ⟨z,h₀,h₁⟩ := Parity.contract_paths (G := G) hc i (lift x hx) (lift y hy)
  exact ⟨z,h₀.trans (Point.ext (he x hx)),h₁.trans (Point.ext (he y hy))⟩

omit [IsAlgClosed K] in
theorem Joined.translate (h : Joined ι) (x n : L.Point (Rational K))
    (hx : (x*n)^2 = 1) (hn : n^2 = 1) :
    ∃ z : G.Point (Rational K)[X],
      Point.extend (Parity.evaluate K (0 : Rational K)) z = ι.point x ∧
      Point.extend (Parity.evaluate K (1 : Rational K)) z = 1 := by
  obtain ⟨z,h₀,h₁⟩ := h _ _ hx hn
  let c := (Algebra.ofId (Rational K) (Rational K)[X]).restrictScalars K
  let q := Point.extend c (ι.point n)
  have hq (t : Rational K) : Point.extend (Parity.evaluate K t) q = ι.point n := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    exact eval_C
  refine ⟨z*q⁻¹,?_,?_⟩
  · rw [map_mul,map_inv,hq,h₀,map_mul,mul_inv_cancel_right]
  rw [map_mul,map_inv,hq,h₁,mul_inv_cancel]

def genericLine (F : G.Flag) (y : F.Y) : G.Point (Rational K) :=
  Point.extend (SplitMap.eval K (fun _ => variableUnit K)) (line F y)

theorem Joined.line_path (h : Joined ι) (w : dL.Representative) {y : FL.Y}
    (hy : dualW0 dL y = -y) :
    ∃ z : G.Point (Rational K)[X],
      Point.extend (Parity.evaluate K (0 : Rational K)) z = ι.point (genericLine FL (-y)) ∧
      Point.extend (Parity.evaluate K (1 : Rational K)) z = 1 := by
  apply h.translate _ (base (Rational K) w.n)
  · have he := congrArg (Point.extend (SplitMap.eval K (fun _ => variableUnit K)))
      (line_involution w (y := -y) (by rw [map_neg,hy]))
    rw [map_pow,map_mul,extend_base,map_one] at he
    exact he
  rw [pow_two,← base_mul,show w.n*w.n = 1 by
    calc
      _ = w.n⁻¹ * w.n := by rw [w.inv]
      _ = 1 := inv_mul_cancel _,base_one]

theorem generic_minor (h : Matches ι e) {a : F.P} {f : A} (hf : F.Minor a f)
    {y : FL.Y} {m : ℕ} (he : Lattice.pair (e.symm a) y = (m : ℤ)) :
    (ι.point (genericLine FL (-y))).eval f = (variableUnit K : Rational K)^m := by
  let t : Fin 1 → (Rational K)ˣ := fun _ => variableUnit K
  have hu : SplitMap.eval K t (SplitMap.universal K 1 0) = (variableUnit K : Rational K) :=
    congrArg Units.val (congrFun (SplitMap.tuple_eval (K := K) t) 0)
  change SplitMap.eval K t ((ι.point (line FL (-y))).eval f) = _
  rw [line_minor h hf he,map_pow,hu]

end
end PhaseTwo.Loop
