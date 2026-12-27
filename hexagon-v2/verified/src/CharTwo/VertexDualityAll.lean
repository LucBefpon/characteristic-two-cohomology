import CharTwo.VertexDualityComponents

/-!
# The full local duality formula for a Cohen–Macaulay model

The comparison in complementary cohomological degrees is retained even
away from the unique possibly nonzero row. This also handles dimension
zero and codimension zero.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K A P R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R]
    {G : AffineGroup K A} {X : G.AlgebraAction P} {Y : G.AlgebraAction R}
    {U : IndexedAlgebra K P ℤ} {W : IndexedAlgebra K R ℤ}
    (h : Compatible X Y) (g : G.Point K) {n : ℕ} {j p : ℤ} {D s : ℕ}
    (hY : Graded W Y) (hd : G.separating)
open AffineGroup
variable {M : Type} [AddCommGroup M] [Module K M] {B : G.Representation M}

variable {h hY hd}

private theorem zero_rep {N : Type} [AddCommGroup N] [Module K N] [Subsingleton N]
    (hd : G.separating) : Nonempty (G.Representation N) := by
  obtain ⟨V,_⟩ := Stage.rational hd (1 : G.Point K →* Module.End K N)
    (fun x => (Stage.Regular.const x).congr (fun _ => Subsingleton.elim _ _))
  exact ⟨V⟩

theorem Bridge.all (H : Bridge U hY h B hd D n s)
    (hz : ∀ k, k ≠ D → ∀ j, Subsingleton (LocalCohomology W k j))
    {i k : ℕ} (he : i + k = D + n) (j : ℤ) : Component U hY h B i k s j := by
  by_cases hi : i = D
  · have hk : k = n := by omega
    subst i k
    exact H.component j
  have hv := H.1 k (by omega)
  have hu := hz i hi (-j)
  have hn : Subsingleton (Omega W i j) := by
    refine ⟨fun f g => LinearMap.ext fun x => ?_⟩
    rw [show x = 0 from Subsingleton.elim _ _,map_zero,map_zero]
  obtain ⟨Q⟩ := zero_rep (N := Omega W i j) hd
  obtain ⟨V⟩ := zero_rep (N := degree U W k (j-s)) hd
  exact ⟨Q,V,LinearEquiv.ofSubsingleton _ _,fun _ _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _,Stage.test hd Q V _ (fun _ _ => Subsingleton.elim _ _),
    Stage.test hd V Q _ (fun _ _ => Subsingleton.elim _ _)⟩

end
end CharTwo.Canonical.Ambient
