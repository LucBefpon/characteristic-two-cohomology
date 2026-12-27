import PhaseTwo.IntervalLift
import PhaseTwo.RepMovingPoint

/-!
# Full Lie locus of the moving Levi in the prescribed orbit closure

The fixed torus of the chosen larger normalizer determines this Levi.
The dense point is identified with its embedded cascade using the
canonical integration, and the orbit embedding tests polynomial vanishing.
-/
namespace PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}

open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hτ : Function.Surjective τ}
    [Algebra.FiniteType K C] {Q : AffineGroup K C} {V : Q.Flag} {dQ : V.Data}
    {redQ : Q.Reductive} {z : Null Q} {u : V.P ≃ₗ[ℤ] V.P} {j : V.P →ₗ[ℤ] F.P}

variable [Algebra.FiniteType K B] {L : AffineGroup K B} {D : L.Flag} {dL : D.Data}

theorem moving_cascade (red : G.Reductive) (d : F.Data)
    (hy : IsConj (expPoint red x).val y) (hv : F.Implements y v.toLinearMap)
    (p : Plus F v y hτ) :
    let H := transverse (subtorus F.T hτ)
    let ι := Hull.incl H
    ∃ (D : (Hull.scheme H).Flag) (dL : D.Data)
      (e : D.P ≃ₗ[ℤ] F.P) (r : dL.CascadeParameters),
      RootPosition d ι dL e v ∧ IsConj (expPoint red x).val (ι.point r.n) ∧
      ∃ g : G.Point K, x.val = localAd g (ι.tangent r.X) := by
  intro H ι
  have redL := central_reductive red d hτ
  have hi := conjugate_inv ((invol_iff _).mp (expPoint red x).property) hy
  have hm : y ∈ H := normalized_moving red d hτ hv (action_involutive hv hi) p.kernel
  obtain ⟨D,dL,e,b,hb⟩ := fixed_position red d hτ hv p.kernel hm
  obtain ⟨r⟩ := dL.cascadeParameters_exist redL
  have hmi : (Hull.member H hm)⁻¹ = Hull.member H hm := by
    apply Hull.point_inj H
    rw [map_inv,Hull.incl_member,hi]
  have hc := push_conj ι (conjugate_cascade redL r hb hmi
    (fun a ha => b.negative a ((dL.mem_signedRoots _).mpr (.inl ha))))
  rw [Hull.incl_member] at hc
  exact ⟨D,dL,e,r,b,hy.trans hc,lie_from_group red redL ι (central_isLevi _) r x (hy.trans hc)⟩

theorem cascade_closure (red : G.Reductive) (redL : L.Reductive) (ι : L.Hom G)
    (r : dL.CascadeParameters) (g : G.Point K) (hg : x.val = localAd g (ι.tangent r.X))
    (b : L.lie) (hb : L.rsq b = 0) : ι.tangent b ∈ Span.closure x := by
  intro t ht
  obtain ⟨_,hr,ho,_⟩ := r.manuscript redL
  let z : Null L := ⟨r.X,hr⟩
  have he (u : L.lie) : L.model.atVector u (ι.pullQ t) = G.model.atVector (ι.tangent u) t :=
    L.model.law.pull_eval G.model.law ι.tangent u t
  have hz : L.polyD.restrict (ι.pullQ t) = 0 := by
    apply ho.lie.locus_embedding
    rw [map_zero]
    apply L.separating_of_smooth redL.smooth
    intro s
    change s.eval (pull redL z (L.polyD.restrict (ι.pullQ t))) = _
    rw [pull_apply,coneEval_poly,map_zero,he]
    change G.model.atVector (ι.tangent (localAd s r.X)) t = 0
    rw [Hom.adjoint_map]
    have hu := (lie_zero red x t).mp ht (ι.point s*g⁻¹)
    rwa [hg,← localAd_mul,inv_mul_cancel_right] at hu
  rw [← he,← coneEval_poly b hb,hz,map_zero]

theorem supported_closure (red : G.Reductive) (d : F.Data)
    (hy : IsConj (expPoint red x).val y) (hv : F.Implements y v.toLinearMap)
    (p : Plus F v y hτ) :
    ∀ b ∈ subgroupLie (transverse (subtorus F.T hτ)), G.rsq b = 0 → b ∈ Span.closure x := by
  let H := transverse (subtorus F.T hτ)
  let ι := Hull.incl H
  obtain ⟨D,dL,e,r,_,_,g,hg⟩ := moving_cascade red d hy hv p
  intro b hb hb'
  obtain ⟨c,rfl⟩ := (Hull.tangent H).ge hb
  apply cascade_closure red (central_reductive red d hτ) ι r g hg
  apply ι.inj_tangent (Hull.onto H)
  rw [map_zero]
  exact (ι.tangent_sq c).trans hb'

end
end PhaseTwo.Interval
