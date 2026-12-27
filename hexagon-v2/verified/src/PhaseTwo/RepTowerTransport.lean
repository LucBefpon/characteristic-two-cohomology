import PhaseTwo.RepTowerCoordinates
import PhaseTwo.RepProductMove

/-!
# Transport from successive local models to any independent residual data
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C E : Type} [Field K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K E]
    {G : AffineGroup K A} {Q : AffineGroup K B} {N : AffineGroup K C} {M : AffineGroup K E}
    {r s t : ℕ}
variable [IsAlgClosed K] [CharP K 2]
    {F : G.Flag} {d : F.Data} {w v : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K}
    {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {V : (residual (subtorus F.T hs)).Flag} {dQ : V.Data}
    {u : V.P ≃ₗ[ℤ] V.P} {j : V.P →ₗ[ℤ] F.P}
    {z : (residual (subtorus F.T hs)).Point K}
    {δ : V.P →ₗ[ℤ] CharTwo.Lattice t} {ht : Function.Surjective δ}
local notation "S₁" => subtorus F.T hs
local notation "S₂" => subtorus V.T ht
local notation "S₀" => subtorus F.T hr
local notation "T₁" => Hull.torus (transverse (subtorus F.T hs)) F.T (torus_subcentral F.T hs)
local notation "T₂" => Hull.torus (transverse (subtorus V.T ht)) V.T (torus_subcentral V.T ht)
local notation "T₀" => Hull.torus (transverse (subtorus F.T hr)) F.T (torus_subcentral F.T hr)
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Span _root_.PhaseTwo.Chart _root_.PhaseTwo.Multiplicity
variable [Algebra.FiniteType K B]
    [Algebra.FiniteType K ((Hull.scheme (transverse (subtorus F.T hs))).rightInvariants
      (inner (subtorus F.T hs)).τ.range)]
    {W : Q.Flag} {df : W.Data} {uf : W.P ≃ₗ[ℤ] W.P} {jf : W.P →ₗ[ℤ] F.P}
    {x : Null (residual (subtorus F.T hs))} {xf : Null Q}

theorem residual_transport (redQ : (residual S₁).Reductive) (redf : Q.Reductive)
    (h : Anti F w n hs) (prf : Projected d w df jf)
    (hvz : V.Implements (expPoint redQ x).val u.toLinearMap)
    (hvzf : W.Implements (expPoint redf xf).val uf.toLinearMap)
    (hp : ∀ a, j (u a) = v (j a)) (hpf : ∀ a, jf (uf a) = v (jf a))
    (hj : ∀ a, (residualMap S₁).point ((T₁).τ a) = V.T.τ (pullPoints K j a))
    (i : (residual S₁).Isomorphism Q)
    (hi : ∀ a, i.hom.point ((residualMap S₁).point ((T₁).τ a)) = W.T.τ (pullPoints K jf a)) :
    (∃ e : Coord xf.property ≃ₐ[K] Coord x.property,
      (lieOrigin redQ x).comp e.toAlgHom = lieOrigin redf xf) ∧
    (∃ e : GroupCoord redf xf ≃ₐ[K] GroupCoord redQ x,
      (groupOne redQ x).comp e.toAlgHom = groupOne redf xf) := by
  have hl := transport_label h prf hvz hvzf hp hpf i.hom (fun a => (congrArg i.hom.point
    (hj a).symm).trans (hi a))
  have hc := conjugate_lifts redf df hl hvzf
    (by rw [← map_inv,(invol_iff _).mp (expPoint redQ x).property])
    ((invol_iff _).mp (expPoint redf xf).property)
  obtain ⟨e,_,he⟩ := iso_lie_orbit redQ redf i hc
  obtain ⟨f,_,hf⟩ := iso_group_orbit redQ redf i hc
  exact ⟨⟨e,he⟩,f,hf⟩


omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K B] in
theorem transport_model {c : A →ₐ[K] K} {b : B →ₐ[K] K} {b' : C →ₐ[K] K} {m : ℕ}
    (he : ∃ e : B ≃ₐ[K] C, b'.comp e.toAlgHom = b)
    (h : ModelAt c (origin b m)) : ModelAt c (origin b' m) := by
  obtain ⟨e,he⟩ := he
  apply h.source_equiv (MvPolynomial.mapAlgEquiv (Fin m) e)
  exact (origin_map e.toAlgHom b' m).trans (congrArg (fun k => origin k m) he)

end PhaseTwo.Rep
