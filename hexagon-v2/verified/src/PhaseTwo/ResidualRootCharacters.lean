import PhaseTwo.ResidualRootChamber

/-!
# Integral characters of the quotient torus

Every character which is trivial on the kernel has a homogeneous
extension on the whole group. This extension is invariant under
the kernel and descends to the quotient, detecting the full integral
lattice even for inseparable kernels.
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

variable [Infinite K] {B : Type} [CommRing B] [Algebra K B] {Q : AffineGroup K B}
    {m : ℕ} {U : G.Torus m} {V : Q.Torus r} {q : G.Hom Q}

theorem character_surj {j : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice m}
    (h : Function.Surjective (pullPoints K j))
    {a : CharTwo.Lattice m} {b : B}
    (hb : ∀ t, (V.τ (pullPoints K j t)).eval b = (character a t : K)) :
    a ∈ LinearMap.range j := by
  have h' := h
  choose u hu using h'
  have he (t) : (V.τ t).eval b = (character a (u t) : K) := by
    simpa only [hu t] using hb (u t)
  have ht (t) : character a (u (pullPoints K j t)) = character a t :=
    Units.ext ((he _).symm.trans (hb t))
  let χ : TorusPoints K r →* Kˣ :=
    { toFun := fun t => character a (u t)
      map_one' := by simpa only [map_one,character_one] using ht 1
      map_mul' := by
        intro t z
        obtain ⟨x,rfl⟩ := h t
        obtain ⟨y,rfl⟩ := h z
        rw [← map_mul,ht,ht,ht,character_mul] }
  obtain ⟨i,hi,_⟩ := V.characters χ ⟨b,he⟩
  refine ⟨i,?_⟩
  by_contra hn
  obtain ⟨t,ht'⟩ := Lattice.separate (K := K) hn
  exact ht' ((character_pull j t i).symm.trans ((hi _).symm.trans (ht t)))

theorem weight_extension {a : CharTwo.Lattice m} (U : G.Torus m) :
    ∃ x, Weight U a x ∧ ∀ t, (U.τ t).eval x = (character a t : K) := by
  obtain ⟨x,hx,hx'⟩ := homogeneous U a
  refine ⟨x,hx,fun t => ?_⟩
  have hh := congrArg G.ε (hx t)
  rw [map_smul,hx',smul_eq_mul,mul_one] at hh
  change (1 : G.Point K).eval _ = _ at hh
  rwa [translate,one_mul] at hh

theorem image_characters {S : G.Torus s}
    {p : CharTwo.Lattice m →ₗ[ℤ] CharTwo.Lattice s}
    (hS : ∀ t, S.τ t = U.τ (pullPoints K p t))
    (hker : ∀ t, q.point (S.τ t) = 1)
    (hinv : ∀ a ∈ G.rightInvariants S.τ.range, ∃ b, q.pull b = a)
    (hV : V.τ.range = U.τ.range.map q.point) :
    ∃ j : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice m, Function.Injective j ∧
      LinearMap.range j = LinearMap.ker p ∧
      ∀ t, q.point (U.τ t) = V.τ (pullPoints K j t) := by
  have hr : (q.point.comp U.τ).range ≤ V.τ.range := by
    rw [hV]
    rintro _ ⟨t,rfl⟩
    exact ⟨U.τ t,⟨t,rfl⟩,rfl⟩
  obtain ⟨j,hj,_⟩ := V.laurent_map (q.point.comp U.τ) (fun b => U.regular (q.pull b)) hr
  have he (t) : q.point (U.τ t) = V.τ (pullPoints K j t) := hj t
  have hs : Function.Surjective (pullPoints K j) := by
    intro z
    have hz : V.τ z ∈ U.τ.range.map q.point := hV.le ⟨z,rfl⟩
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := hz
    exact ⟨t,V.injective ((he t).symm.trans ht)⟩
  refine ⟨j,?_,le_antisymm ?_ ?_,he⟩
  · intro a b hab
    by_contra hn
    obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
    obtain ⟨z,rfl⟩ := hs t
    exact ht (by rw [character_pull,character_pull,hab])
  · rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    by_contra hn
    obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
    have hh : pullPoints K j (pullPoints K p t) = 1 := V.injective (by
      rw [← he,← hS,hker,map_one])
    exact ht (by rw [← character_pull,← character_pull,hh,character_one,character_zero])
  · intro a ha
    obtain ⟨x,hx,hx'⟩ := weight_extension (a := a) U
    have hx0 : Weight S 0 x := by
      intro t
      rw [hS,hx,character_pull,LinearMap.mem_ker.mp ha]
    obtain ⟨b,hb⟩ := hinv x (zero_iff.mp hx0)
    exact character_surj (V := V) (b := b) hs (fun t => by
      rw [← he,Hom.point_eval,hb,hx'])

end
end PhaseTwo.Residual

