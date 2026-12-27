import PhaseTwo.ResidualRootInvolution
import PhaseTwo.ResidualRootMap

/-!
# Weyl actions on the torus quotient

A normalizer for the quotient lifts through M. Conversely a normalizer
of M descends to the quotient. The resulting actions on the quotient
character lattice and the full ambient lattice intertwine integrally.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] 
    [CommRing A] [Algebra K A] 
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B} {ι : M.Hom G}
    {hs : Function.Surjective π} {D : M.Flag} {dM : D.Data}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}

variable {C E : Type} [CommRing C] [Algebra K C] [CommRing E] [Algebra K E]
    {N : AffineGroup K C} {Q : AffineGroup K E} {V : Q.Flag} {dQ : V.Data}
    {U : N.Torus F.rank} {S : N.Torus s}
    {k : M.Hom N} {l : N.Hom G} {q : N.Hom Q}

variable {f : M.Hom Q} {j : V.P →ₗ[ℤ] F.P}

structure Transfer (D : M.Flag) (V : Q.Flag) (f : M.Hom Q) (c : V.P →ₗ[ℤ] D.P) : Prop where
  bijective : Function.Bijective (f.point (R := K))
  torus : V.T.τ.range = D.T.τ.range.map f.point
  placement : Placed V c f D.T

variable [IsAlgClosed K]

theorem transfer [CharP K 2] [Algebra.FiniteType K B] [Algebra.FiniteType K E]
    (redM : M.Reductive) (redQ : Q.Reductive) (hc : CentralIsogeny f)
    (hf : Function.Bijective (f.point (R := K)))
    {j : (hc.pushFlag redM redQ D).P →ₗ[ℤ] F.P}
    (he : ∀ a, u (j a) = hc.characterPull redM redQ D a) :
    Transfer D (hc.pushFlag redM redQ D) f (u.comp j) := by
  have h : u.comp j = hc.characterPull redM redQ D := LinearMap.ext he
  rw [h]
  exact ⟨hf,hc.pushFlag_torus redM redQ D,hc.characterPull_spec redM redQ D⟩

variable {c : V.P →ₗ[ℤ] D.P} {x : M.Point K}
    {v : D.P ≃ₗ[ℤ] D.P} {v' : V.P ≃ₗ[ℤ] V.P} {g : F.P ≃ₗ[ℤ] F.P}

omit [IsAlgClosed K] in
theorem Transfer.mem (r : Transfer D V f c) {y : M.Point K} :
    f.point y ∈ V.T.τ.range ↔ y ∈ D.T.τ.range := by
  rw [r.torus]
  refine ⟨?_,fun hy => ⟨_,hy,rfl⟩⟩
  rintro ⟨z,hz,he⟩
  exact r.bijective.injective he ▸ hz

theorem Transfer.lift (r : Transfer D V f c) (hv : V.Implements (f.point x) v'.toLinearMap) :
    ∃ v : D.P ≃ₗ[ℤ] D.P, D.Implements x v.toLinearMap := by
  have ht (y) : y ∈ D.T.τ.range ↔ x⁻¹*y*x ∈ D.T.τ.range := by
    rw [← r.mem,← r.mem,map_mul,map_mul,map_inv]
    exact normalize_torus hv _
  obtain ⟨v,hy,_⟩ := D.normalizer_action ht
  exact ⟨v,hy⟩

theorem Transfer.push (r : Transfer D V f c) (hv : D.Implements x v.toLinearMap) :
    ∃ v' : V.P ≃ₗ[ℤ] V.P, V.Implements (f.point x) v'.toLinearMap := by
  have ht (y) : y ∈ V.T.τ.range ↔ (f.point x)⁻¹*y*f.point x ∈ V.T.τ.range := by
    obtain ⟨z,rfl⟩ := r.bijective.surjective y
    rw [← map_inv,← map_mul,← map_mul,r.mem,r.mem]
    exact normalize_torus hv _
  obtain ⟨v',hy,_⟩ := V.normalizer_action ht
  exact ⟨v',hy⟩

theorem Transfer.action (r : Transfer D V f c)
    (hv : D.Implements x v.toLinearMap) (hv' : V.Implements (f.point x) v'.toLinearMap)
    (a : V.P) : c (v' a) = v (c a) := by
  by_contra hne
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  obtain ⟨q,hq,hq'⟩ := hv t
  obtain ⟨z,hz,hz'⟩ := hv' (pullPoints K c t)
  have he : pullPoints K c q = z := by
    apply V.T.injective
    rw [← hz,← r.placement t,← map_inv,← map_mul,← map_mul,hq,r.placement _]
  apply ht
  rw [← character_pull]
  exact (hz' a).trans ((by rw [← he,character_pull] : character a z = character (c a) q).trans
    (hq' (c a)).symm)

theorem Projected.action (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    (z : Projected d w dQ j) (r : Transfer D V f (u.comp j))
    (hv : D.Implements x v.toLinearMap) (hv' : V.Implements (f.point x) v'.toLinearMap)
    (hg : F.Implements (ι.point x) g.toLinearMap)
    (a : V.P) : j (v' a) = g (j a) := by
  have hf : w (g (j a)) = g (j a) := (h.kernel _).mp
    ((e.anti_action hg (j a)).trans ((h.kernel _).mpr (z.fixed a)))
  exact p.inj_fixed (z.fixed _) hf ((r.action hv hv' a).trans (b.action hv hg (j a)).symm)

theorem Projected.normalizer (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    (z : Projected d w dQ j) (r : Transfer D V f (u.comp j))
    {y : Q.Point K} (hy : V.Implements y v'.toLinearMap) :
    ∃ (x : M.Point K) (v : D.P ≃ₗ[ℤ] D.P) (g : F.P ≃ₗ[ℤ] F.P),
      f.point x = y ∧ D.Implements x v.toLinearMap ∧ F.Implements (ι.point x) g.toLinearMap ∧
      (∀ a, j (v' a) = g (j a)) ∧ (∀ a, u (g a) = v (u a)) ∧ ∀ a, π (g a) = π a := by
  obtain ⟨x,rfl⟩ := r.bijective.surjective y
  obtain ⟨v,hv⟩ := r.lift hy
  obtain ⟨g,hg,hu',hπ⟩ := b.normalizer h p e hv
  exact ⟨x,v,g,rfl,hv,hg,z.action h p e b r hv hy hg,hu',hπ⟩

theorem Projected.restrict (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    (z : Projected d w dQ j) (r : Transfer D V f (u.comp j))
    (hg : F.Implements (ι.point x) g.toLinearMap) :
    ∃ v' : V.P ≃ₗ[ℤ] V.P, V.Implements (f.point x) v'.toLinearMap ∧
      ∀ a, j (v' a) = g (j a) := by
  obtain ⟨v,hv,_⟩ := b.restrict p e hg
  obtain ⟨v',hv'⟩ := r.push hv
  exact ⟨v',hv',z.action h p e b r hv hv' hg⟩

end
end PhaseTwo.Residual

