import PhaseTwo.ResidualRootProjection

/-!
# Compatible bases across the central isogeny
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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K E]

theorem FixedBase.project (redM : M.Reductive) (redQ : Q.Reductive)
    (h : Anti F w n hs) (p : Plus F w n hu) (e : FixedEmbedding F n hs (l.comp k))
    (b : FixedBase d w (l.comp k) dM u) (hl : l.ClosedImmersion)
    (hU : ∀ t, l.point (U.τ t) = F.T.τ t) (hS : ∀ t, S.τ t = U.τ (pullPoints K π t))
    (hker : ∀ t, q.point (S.τ t) = 1)
    (hinv : ∀ a ∈ N.rightInvariants S.τ.range, ∃ z, q.pull z = a)
    (hc : CentralIsogeny (q.comp k)) :
    let W := hc.pushFlag redM redQ D
    ∃ (dQ : W.Data) (j : W.P →ₗ[ℤ] F.P), Projected d w dQ j ∧
      (∀ t, q.point (U.τ t) = W.T.τ (pullPoints K j t)) ∧
      W.T.τ.range = U.τ.range.map q.point ∧
      ∀ x, u (j x) = hc.characterPull redM redQ D x := by
  intro W
  obtain ⟨dQ⟩ := W.data_exists redQ
  let c := hc.characterPull redM redQ D
  have hV : W.T.τ.range = U.τ.range.map q.point :=
    (hc.pushFlag_torus redM redQ D).trans (b.placement.torus_image h p hl hU hS hker)
  obtain ⟨j,hj,hr,ht⟩ := image_characters hS hker hinv hV
  have he : ∀ x : W.P, u (j x) = c x :=
    b.placement.agrees hl hU ht (hc.characterPull_spec redM redQ D)
  have hf (x : W.P) : w (j x) = j x := (h.kernel _).mp (LinearMap.mem_ker.mp
    (hr.le ⟨x,rfl⟩))
  have hm (x : W.P) : x ∈ dQ.roots ↔ j x ∈ d.roots := by
    constructor
    · intro hx
      have hc' := hc.root_pull redM redQ dM dQ hx
      obtain ⟨a,ha,ha',ha''⟩ := (b.positive _).mp hc'
      exact p.inj_fixed ha' (hf x) (ha''.trans (he x).symm) ▸ ha
    intro hx
    have hb : c x ∈ dM.roots := (b.positive _).mpr ⟨j x,hx,hf x,he x⟩
    rw [← hc.roots_image_eq redM redQ dM dQ] at hb
    obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp hb
    exact hc.characterPull_injective redM redQ D hy' ▸ hy
  refine ⟨dQ,j,⟨hj,fun a => by rw [hr,LinearMap.mem_ker,h.kernel],hm,?_⟩,ht,hV,he⟩
  intro y hy x
  rw [hc.pair_push redM redQ dM dQ hy (hc.root_pull redM redQ dM dQ hy),
    b.pair h p e ((hm y).mp hy) (hf y),he,he]

end
end PhaseTwo.Residual

