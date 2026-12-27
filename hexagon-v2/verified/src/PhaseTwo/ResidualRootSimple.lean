import PhaseTwo.ResidualRootRank
import PhaseTwo.RepOpenLabel

/-!
# The residual simple system for an open involution

For an open representative, height is preserved on a positive root
precisely when the root is fixed, and strictly decreases otherwise.
Consequently a decomposition of a fixed positive root into positive
roots is itself fixed term by term.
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


theorem fixed_summands (hp : d.PositiveHeights)
    (hsign : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    {a c : F.P} (ha : a ∈ d.roots) (hc : c ∈ d.roots) (he : w (a+c) = a+c) :
    w a = a ∧ w c = c := by
  have h (x) (hx : x ∈ d.roots) : w x = x ∨ d.height (w x) < d.height x := by
    rcases hsign x hx with hx' | hx'
    · exact Or.inl hx'
    have h₁ := hp x hx
    have h₂ := hp _ hx'
    rw [height,neg_pair] at h₂
    rw [height] at h₁
    right
    rw [height,height]
    omega
  have hs := congrArg d.height he
  rw [map_add,d.height_add,d.height_add] at hs
  rcases h a ha with h₁|h₁ <;> rcases h c hc with h₂|h₂
  · exact ⟨h₁,h₂⟩
  · rw [h₁] at hs
    omega
  · rw [h₂] at hs
    omega
  omega

theorem Projected.simple {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j)
    (hp : d.PositiveHeights) (hsign : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (x : V.P) : x ∈ simpleRoots dQ.roots ↔ j x ∈ simpleRoots d.roots := by
  rw [mem_simpleRoots,mem_simpleRoots,z.positive]
  apply and_congr_right
  intro _
  constructor
  · intro hx a ha c hc he
    obtain ⟨h₁,h₂⟩ := fixed_summands hp hsign ha hc (by rw [he,z.fixed])
    obtain ⟨y,rfl⟩ := (z.image a).mpr h₁
    obtain ⟨q,rfl⟩ := (z.image c).mpr h₂
    exact hx y ((z.positive _).mpr ha) q ((z.positive _).mpr hc)
      (z.injective (by rw [map_add,he]))
  intro hx a ha c hc he
  exact hx _ ((z.positive _).mp ha) _ ((z.positive _).mp hc) (by rw [← map_add,he])

theorem FixedBase.simple (p : Plus F w n hu) (b : FixedBase d w ι dM u)
    (hp : d.PositiveHeights) (hsign : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    {a : F.P} (hf : w a = a) :
    u a ∈ simpleRoots dM.roots ↔ a ∈ simpleRoots d.roots := by
  rw [mem_simpleRoots,mem_simpleRoots,b.positive]
  constructor
  · rintro ⟨⟨c,hc,hc',he⟩,h⟩
    refine ⟨p.inj_fixed hc' hf he ▸ hc,fun x hx y hy hxy => ?_⟩
    obtain ⟨hx',hy'⟩ := fixed_summands hp hsign hx hy (by rw [hxy,hf])
    exact h _ ((b.positive _).mpr ⟨x,hx,hx',rfl⟩) _ ((b.positive _).mpr ⟨y,hy,hy',rfl⟩)
      (by rw [← map_add,hxy])
  rintro ⟨ha,h⟩
  refine ⟨⟨a,ha,hf,rfl⟩,fun x hx y hy he => ?_⟩
  obtain ⟨x',hx',h₁,rfl⟩ := (b.positive _).mp hx
  obtain ⟨y',hy',h₂,rfl⟩ := (b.positive _).mp hy
  exact h _ hx' _ hy' (p.inj_fixed (by rw [map_add,h₁,h₂]) hf (by rw [map_add,he]))

theorem Projected.positive_image {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j) :
    dQ.roots.image j = d.roots.filter (fun a => w a = a) := by
  ext a
  rw [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(z.positive _).mp hx,z.fixed _⟩
  rintro ⟨ha,hf⟩
  obtain ⟨x,rfl⟩ := (z.image _).mpr hf
  exact ⟨x,(z.positive _).mpr ha,rfl⟩

theorem FixedBase.positive_image (b : FixedBase d w ι dM u) :
    (d.roots.filter (fun a => w a = a)).image u = dM.roots := by
  ext x
  rw [Finset.mem_image,b.positive]
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨a,⟨ha,hf⟩,he⟩ => ⟨a,ha,hf,he⟩,
    fun ⟨a,ha,hf,he⟩ => ⟨a,⟨ha,hf⟩,he⟩⟩

theorem Projected.count {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j)
    (hsig : d.Signed) : p_w d w + dQ.N = d.N := by
  rw [p_w_eq_N_sub_fixed_pos hsig]
  have h := Finset.card_filter_le d.roots (fun a => w a = a)
  rw [← z.positive_image,Finset.card_image_of_injective _ z.injective] at h ⊢
  exact Nat.sub_add_cancel h

theorem FixedBase.count (p : Plus F w n hu) (b : FixedBase d w ι dM u)
    (hsig : d.Signed) : p_w d w + dM.N = d.N := by
  have h : dM.roots.card = (d.roots.filter (fun a => w a = a)).card := by
    rw [← b.positive_image]
    exact Finset.card_image_of_injOn (fun _ ha _ hc he => p.inj_fixed
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2 he)
  rw [p_w_eq_N_sub_fixed_pos hsig,show dM.N = _ from h]
  exact Nat.sub_add_cancel (Finset.card_filter_le _ _)

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]

theorem Projected.open_simple {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j)
    (red : G.Reductive) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ho : OpenAt F n) :
    (simpleRoots dQ.roots).image j = (simpleRoots d.roots).filter (fun a => w a = a) := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have h := z.simple rank.support.positive (open_label red d hi hn (open_cell_self ho)).2.2
  ext a
  rw [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(h _).mp hx,z.fixed _⟩
  rintro ⟨ha,hf⟩
  obtain ⟨x,rfl⟩ := (z.image _).mpr hf
  exact ⟨x,(h _).mpr ha,rfl⟩

end
end PhaseTwo.Residual

