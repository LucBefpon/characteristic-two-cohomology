import PhaseTwo.ResidualRootCharacters
import PhaseTwo.ResidualRootReflection

/-!
# The quotient torus and its based root datum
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

structure Projected (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) (dQ : V.Data)
    (j : V.P →ₗ[ℤ] F.P) : Prop where
  injective : Function.Injective j
  image : ∀ a, a ∈ LinearMap.range j ↔ w a = a
  positive : ∀ b, b ∈ dQ.roots ↔ j b ∈ d.roots
  pair : ∀ b ∈ dQ.roots, ∀ x,
    Lattice.pair x (dQ.coroot b) = Lattice.pair (j x) (d.coroot (j b))

theorem Projected.fixed {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j)
    (b : V.P) : w (j b) = j b := (z.image _).mp ⟨b,rfl⟩

theorem Projected.signed {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j)
    (b : V.P) : b ∈ dQ.signedRoots ↔ j b ∈ d.signedRoots := by
  rw [dQ.mem_signedRoots,d.mem_signedRoots,z.positive,z.positive,map_neg]

theorem Projected.reflection {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j)
    {b : V.P} (hb : b ∈ dQ.roots) (x : V.P) :
    j (dQ.rootReflection b x) = d.rootReflection (j b) (j x) := by
  rw [dQ.reflection_apply,d.reflection_apply,z.pair _ hb,map_sub,map_smul]

theorem Projected.roots {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j) :
    dQ.signedRoots.image j = fixedRoots d w := by
  ext a
  rw [Finset.mem_image,fixedRoots,Finset.mem_filter]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨(z.signed b).mp hb,z.fixed b⟩
  rintro ⟨ha,hf⟩
  obtain ⟨b,rfl⟩ := (z.image a).mpr hf
  exact ⟨b,(z.signed b).mpr ha,rfl⟩

variable [IsAlgClosed K]

theorem Placed.torus_image (h : Anti F w n hs) (p : Plus F w n hu)
    (hl : l.ClosedImmersion) (hU : ∀ t, l.point (U.τ t) = F.T.τ t)
    (hS : ∀ t, S.τ t = U.τ (pullPoints K π t))
    (ht : Placed F u (l.comp k) D.T) (hker : ∀ t, q.point (S.τ t) = 1) :
    D.T.τ.range.map (q.comp k).point = U.τ.range.map q.point := by
  have hk (z) : k.point (D.T.τ z) = U.τ (pullPoints K u z) :=
    hl.injective ((ht z).trans (hU _).symm)
  apply le_antisymm
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨k.point (D.T.τ z),⟨_,(hk z).symm⟩,rfl⟩
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  obtain ⟨a,b,he⟩ := p.product h (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
  have ht' : t = pullPoints K u a * pullPoints K π b := by
    apply F.T.injective
    rw [map_mul,he,subtorus_at,subtorus_at]
  refine ⟨D.T.τ a,⟨a,rfl⟩,?_⟩
  change q.point (k.point (D.T.τ a)) = q.point (U.τ t)
  rw [hk,ht',map_mul,← hS,map_mul,hker,mul_one]

theorem Placed.agrees (hl : l.ClosedImmersion) (hU : ∀ t, l.point (U.τ t) = F.T.τ t)
    (ht : Placed F u (l.comp k) D.T)
    {j : V.P →ₗ[ℤ] F.P} {c : V.P →ₗ[ℤ] D.P}
    (hj : ∀ t, q.point (U.τ t) = V.T.τ (pullPoints K j t))
    (hc : ∀ z, (q.comp k).point (D.T.τ z) = V.T.τ (pullPoints K c z)) :
    ∀ x, u (j x) = c x := by
  intro x
  by_contra hn
  obtain ⟨t,ht'⟩ := Lattice.separate (K := K) hn
  have hk : k.point (D.T.τ t) = U.τ (pullPoints K u t) :=
    hl.injective ((ht t).trans (hU _).symm)
  have he : pullPoints K j (pullPoints K u t) = pullPoints K c t :=
    V.T.injective ((hj _).symm.trans ((congrArg q.point hk).symm.trans (hc t)))
  exact ht' (by rw [← character_pull,← character_pull,← character_pull,he])

end
end PhaseTwo.Residual

