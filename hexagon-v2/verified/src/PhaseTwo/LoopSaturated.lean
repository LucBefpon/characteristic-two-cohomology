import PhaseTwo.LoopPath

/-!
# Principal-minor homotopy invariance forces simple saturation

Endpoint values are nonzero because the constructed path has both
endpoints in the torus. No control on its intermediate points is needed.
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

open CharTwo.Highest
open CharTwo.ExtensionA204.ChowObstruction

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem Joined.saturated (h : Joined ι) (red : G.Reductive) (redL : L.Reductive)
    (law : Minor.Law G) (hp : LeviFace d ι dL e μ) : SimpleSaturated dL := by
  by_contra hn
  obtain ⟨w,y,m,a,hy,hm,hd,ha,he⟩ := witness red redL hp hn
  obtain ⟨f,hf⟩ := all_dominant_realized red F d hd
  obtain ⟨z,h₀,h₁⟩ := h.line_path w hy
  have hv₀ : (Point.extend (Parity.evaluate K (0 : Rational K)) z).eval f =
      (variableUnit K : Rational K)^m := by rw [h₀,generic_minor hp.matches hf he]
  have hv₁ : (Point.extend (Parity.evaluate K (1 : Rational K)) z).eval f = 1 := by
    rw [h₁,Point.one_eval,hf.norm,map_one]
  obtain ⟨b,hb⟩ := law d (n := 2*m) (by omega) hd hf ha z
    (by rw [hv₀]; exact pow_ne_zero _ (variableUnit K).ne_zero) (by rw [hv₁]; exact one_ne_zero)
  rw [hv₀,hv₁,mul_one] at hb
  exact variable_not_power hm b hb

theorem saturated_of_face_contraction (red : G.Reductive) (redL : L.Reductive)
    (law : Minor.Law G) (hp : LeviFace d ι dL e μ)
    {S : Type} [CommRing S] [Algebra K S] (i : A →ₐ[K] S) (j : S →ₐ[K] L.Involutions)
    (hj : j.comp i = (Inversion.restrict L.σ).comp ι.pull)
    (hc : A1Contractible K S) : SimpleSaturated dL :=
  (joined_of_contraction i j hj hc).saturated red redL law hp

omit [Algebra.FiniteType K B] [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem full_face (d : F.Data) :
    LeviFace d (Hom.id G) d (LinearEquiv.refl ℤ F.P) 0 := by
  refine ⟨?_,fun a _ => (pair_zero a).ge,fun a => ?_⟩
  · intro t
    have ht : pullPoints K (LinearEquiv.refl ℤ F.P).symm.toLinearMap t = t :=
      funext fun i => character_unit t i
    rw [ht]
    rfl
  change a ∈ d.roots ↔ a ∈ d.roots ∧ Lattice.pair a 0 = 0
  rw [pair_zero,and_iff_left rfl]

theorem saturated_of_contraction (red : G.Reductive) (law : Minor.Law G)
    (hc : A1Contractible K G.Involutions) (d : F.Data) : SimpleSaturated d :=
  saturated_of_face_contraction red red law (full_face d) (Inversion.restrict G.σ)
    (AlgHom.id K G.Involutions) rfl hc

end
end PhaseTwo.Loop
