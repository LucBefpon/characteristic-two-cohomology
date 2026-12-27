import PhaseTwo.SliceInduction

/-! # Paired marks exhaust both sets of rational points -/
namespace PhaseTwo.Slice
open _root_.PhaseTwo.Interval CharTwo.Extension.OrbitGeometry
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
variable {x₀ : Null G} {c : GroupCoord red x →ₐ[K] K} {y₀ : G.Point K}
    {v₀ : F.P ≃ₗ[ℤ] F.P} {k₀ : GroupCoord red x₀ →ₐ[K] K}
variable {Lx : Coord x.property →ₐ[K] K} {a : F.P} {p : d.RootGroups}
open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}

theorem group_point (c : GroupCoord red x →ₐ[K] K) :
    ∃ x₀ : Null G, c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
      ∃ Lx : Coord x.property →ₐ[K] K, Lx.comp (lieRestrict x) = G.model.atVector x₀.val := by
  let n : G.Point K := ⟨c.comp (groupRestrict red x)⟩
  have hn : On red x n := ⟨c,rfl⟩
  obtain ⟨x₀,hx₀⟩ := (expEquiv red).surjective ⟨n,hn.square⟩
  have he : (expPoint red x₀).val = n := congrArg Subtype.val hx₀
  exact ⟨x₀,by rw [he],(mem_closure _ _).mp ((paired_incidence red x x₀).mp
    (by rw [he];exact hn))⟩

theorem lie_point (red : G.Reductive) (Lx : Coord x.property →ₐ[K] K) :
    ∃ x₀ : Null G, Lx.comp (lieRestrict x) = G.model.atVector x₀.val ∧
      ∃ c : GroupCoord red x →ₐ[K] K, c.comp (groupRestrict red x) = (expPoint red x₀).val.eval := by
  let r := Lx.comp (lieRestrict x)
  let t := G.model.basis.equivFun.symm (fun i => r (MvPolynomial.X i))
  have he : r = G.model.atVector t := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [Restricted.atVector_X]
    exact (congrFun (G.model.basis.equivFun.apply_symm_apply (fun j => r (MvPolynomial.X j))) i).symm
  have ht : G.polyD.equations.radical ≤ RingHom.ker r := by
    intro a ha
    have hz : G.polyD.restrict a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    change Lx (quotient x.property (G.polyD.restrict a)) = 0
    rw [hz,map_zero,map_zero]
  rw [he] at ht
  have ht' : G.rsq t = 0 := by
    have hm := (G.model.atVector_cone t).mp ht
    rw [← G.model_rsq,← G.model.proj_incl (G.model.squareMap t),
      G.model.incl_squareMap,hm,map_zero]
  exact ⟨⟨t,ht'⟩,he,(paired_incidence red x ⟨t,ht'⟩).mpr
    ((mem_closure x t).mpr ⟨Lx,he⟩)⟩


end
end PhaseTwo.Slice
