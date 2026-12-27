import PhaseTwo.ResidualRootTransport

/-!
# Compatible bases for the two residual groups

We keep the actual torus coordinates and the maps to the ambient group
and the quotient. The result applies to all normalizer involutions.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines

variable {hs : Function.Surjective π}
    {C : Type} [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {N : AffineGroup K C} {H : Subgroup (N.Point K)} {θ : N.Hom N}
    {U : N.Torus F.rank} {S : N.Torus s} {l : N.Hom G}

theorem Factors.bases (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (h : Anti F w n hs)
    (redN : N.Reductive) (f : Factors H S θ)
    (e : FixedEmbedding F n hs (l.comp (Hull.incl H))) (hl : l.ClosedImmersion)
    (hU : ∀ t, l.point (U.τ t) = F.T.τ t) (hS : ∀ t, S.τ t = U.τ (pullPoints K π t)) :
    let sep := N.separating_of_smooth redN.smooth
    let q := projection sep f.central
    letI := f.target_finite redN
    let hc := f.central_isogeny redN
    ∃ (D : (Hull.scheme H).Flag) (dM : D.Data) (u : F.P →ₗ[ℤ] D.P)
      (hu : Function.Surjective u), Plus F w n hu ∧
      FixedBase d w (l.comp (Hull.incl H)) dM u ∧
      let W := hc.pushFlag (f.source redN) (f.target redN) D
      ∃ (dQ : W.Data) (j : W.P →ₗ[ℤ] F.P), Projected d w dQ j ∧
        (∀ t, q.point (U.τ t) = W.T.τ (pullPoints K j t)) ∧
        W.T.τ.range = U.τ.range.map q.point ∧
        ∀ x, u (j x) = hc.characterPull (f.source redN) (f.target redN) D x := by
  intro sep q
  let := f.target_finite redN
  intro hc
  obtain ⟨D,dM,u,hu,p,b⟩ := e.base red (f.source redN) d hn hi h
  have hker (t) : q.point (S.τ t) = 1 := (fibre sep f.central _).mpr (by
    rw [S.splitMap_ground]
    exact ⟨t,rfl⟩)
  have hinv : ∀ a ∈ N.rightInvariants S.τ.range, ∃ z, q.pull z = a :=
    fun a ha => ⟨⟨a,ha⟩,rfl⟩
  exact ⟨D,dM,u,hu,p,b,b.project (f.source redN) (f.target redN) h p e hl hU hS hker hinv hc⟩

theorem Anti.bases (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (h : Anti F w n hs)
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ) :
    let J := transverse (subtorus F.T hs)
    let U := Hull.torus J F.T (torus_subcentral F.T hs)
    let redN := central_reductive red d hs
    let sep := (Hull.scheme J).separating_of_smooth redN.smooth
    let q := projection sep f.central
    letI := f.target_finite redN
    let hc := f.central_isogeny redN
    ∃ (D : (Hull.scheme (fixed θ)).Flag) (dM : D.Data) (u : F.P →ₗ[ℤ] D.P)
      (hu : Function.Surjective u), Plus F w n hu ∧
      FixedBase d w ((Hull.incl J).comp (Hull.incl (fixed θ))) dM u ∧
      let W := hc.pushFlag (f.source redN) (f.target redN) D
      ∃ (dQ : W.Data) (j : W.P →ₗ[ℤ] F.P), Projected d w dQ j ∧
        (∀ t, q.point (U.τ t) = W.T.τ (pullPoints K j t)) ∧
        W.T.τ.range = U.τ.range.map q.point ∧
        ∀ x, u (j x) = hc.characterPull (f.source redN) (f.target redN) D x := by
  let J := transverse (subtorus F.T hs)
  let U := Hull.torus J F.T (torus_subcentral F.T hs)
  have hU : ∀ t, (Hull.incl J).point (U.τ t) = F.T.τ t := fun _ => rfl
  have hS : ∀ t, (inner (subtorus F.T hs)).τ t = U.τ (pullPoints K π t) :=
    fun t => Hull.point_inj J (subtorus_at F.T hs t)
  exact f.bases red d hn hi h (central_reductive red d hs) (fixed_embedding hθ)
    (Hull.onto J) hU hS

end
end PhaseTwo.Residual

