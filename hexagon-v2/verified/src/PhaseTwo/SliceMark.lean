import PhaseTwo.IntervalPair
import PhaseTwo.RepRootInterval

/-! # Conjugating the two marked Lie points independently -/
namespace PhaseTwo.Slice
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {a b c : F.P} {n y : G.Point K}
open CharTwo.Extension.OrbitGeometry
variable {L : AffineGroup K B} {D : L.Flag} {dL : D.Data}
    {ι : L.Hom G} {e : D.P ≃ₗ[ℤ] F.P}

variable {E : Type} [CommRing E] [Algebra K E] {Q : AffineGroup K C}
    {R : AffineGroup K E} {V : Q.Flag} {W : R.Flag} {dQ : V.Data} {dR : W.Data}
    {j : V.P →ₗ[ℤ] F.P} {ιR : R.Hom Q} {ε : W.P ≃ₗ[ℤ] V.P} {u : V.P ≃ₗ[ℤ] V.P}

variable [CharP K 2] {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {P : LieProjection (subtorus F.T hs) Q}

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C] [Algebra.FiniteType K E] {p : d.RootGroups}
variable {red : G.Reductive} {redQ : Q.Reductive} {x x₀ : Null G} {z z₀ : Null Q}

variable {Lx : Coord x.property →ₐ[K] K} {Lz : Coord z.property →ₐ[K] K}

theorem inverse_mark (red : G.Reductive)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    {k : G.Point K} {t : G.lie} (hk : x₀.val = localAd k t) :
    (Lx.comp (closedAct red.smooth x k⁻¹).toAlgHom).comp (lieRestrict x) =
      G.model.atVector t := by
  have h := lie_mark red k⁻¹ hl
  change (Lx.comp (closedAct red.smooth x k⁻¹).toAlgHom).comp (lieRestrict x) =
    G.model.atVector (localAd k⁻¹ x₀.val) at h
  rw [hk,← localAd_mul,inv_mul_cancel,localAd_one] at h
  exact h

theorem lie_product (red : G.Reductive) (redQ : Q.Reductive)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hl' : Lz.comp (lieRestrict z) = Q.model.atVector z₀.val)
    {t : G.lie} {t' : Q.lie}
    (ht : ∃ k, x₀.val = localAd k t) (ht' : ∃ k, z₀.val = localAd k t')
    {j : ℕ}
    (h : ∀ {b : Coord z.property →ₐ[K] K} {c : Coord x.property →ₐ[K] K},
      b.comp (lieRestrict z) = Q.model.atVector t' →
      c.comp (lieRestrict x) = G.model.atVector t →
      ∃ φ : Coord x.property →ₐ[K] MvPolynomial (Fin j) (Coord z.property),
        JetAt φ (origin b j) ∧ (origin b j).comp φ = c) :
    ModelAt Lx (origin Lz j) := by
  obtain ⟨k,hk⟩ := ht
  obtain ⟨k',hk'⟩ := ht'
  obtain ⟨φ,hφ,hφ'⟩ := h (inverse_mark redQ hl' hk') (inverse_mark red hl hk)
  obtain ⟨ψ,hψ,hψ'⟩ := unmove_chart (closedAct red.smooth x k⁻¹)
    (closedAct redQ.smooth z k'⁻¹) hφ hφ'
  exact ModelAt.of_jet hψ hψ'


end
end PhaseTwo.Slice
