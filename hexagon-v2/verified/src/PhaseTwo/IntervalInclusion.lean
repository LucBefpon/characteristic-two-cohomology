import PhaseTwo.IntervalGerm

/-! # Residual orbit inclusion on the group chart -/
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

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {D : M.Flag} {dM : D.Data}
    {e : M.Hom G} {ρ : F.P →ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {m m' : M.Point K} {u : D.P ≃ₗ[ℤ] D.P}

variable {L : Type} [CommRing L] [Algebra K L] {N : AffineGroup K L}
    {r : ℕ} {T : N.Torus r} {s : N.separating} {hc : T.τ.range ≤ Subgroup.center (N.Point K)}
    {ι : Type} [Fintype ι] {a : Frame T}
    [Algebra.FiniteType K (N.rightInvariants T.τ.range)]
    {α : M.Hom (quotientGroup s hc)} {redQ : (quotientGroup s hc).Reductive}
    {z : Null (quotientGroup s hc)} {p : GroupCoord red x →ₐ[K] K}
    {φ : G.Involutions →ₐ[K] Piece a (baseI s hc) ι}


variable {x₀ : Null G} {z₀ : Null (quotientGroup s hc)}
    {y₀ : G.Point K} {m₀ : M.Point K} {u₀ : D.P ≃ₗ[ℤ] D.P}
open _root_.PhaseTwo.Slice

omit [CharP K 2] [Algebra.FiniteType K (N.rightInvariants T.τ.range)] in
theorem base_inj [Algebra.FiniteType K C] [IsDomain C]
    {f : N.rightInvariants T.τ.range →ₐ[K] C} {k : C →ₐ[K] K}
    (hk : k.comp f = N.ε.comp (N.rightInvariants T.τ.range).val) :
    Function.Injective (baseMap a f ι) := by
  let := poly_type K (ι ⊕ Fin r) C
  let := piece_type (ι := ι) a f
  refine (jet_injective (loc_jet (mark hk a ι))).comp ?_
  exact MvPolynomial.C_injective _ _

theorem base_one (redQ : (quotientGroup s hc).Reductive) (z : Null (quotientGroup s hc)) :
    (groupOne redQ z).comp (groupRes redQ z) = atIdentity (quotientGroup s hc) := by
  apply AlgHom.ext
  intro b
  obtain ⟨c,rfl⟩ := Inversion.restrict_surjective (quotientGroup s hc).σ b
  exact groupOne_apply redQ z c

theorem residual_origin (redQ : (quotientGroup s hc).Reductive) (z : Null (quotientGroup s hc)) :
    (groupOne redQ z).comp ((groupRes redQ z).comp (baseI s hc)) =
      N.ε.comp (N.rightInvariants T.τ.range).val := by
  rw [← AlgHom.comp_assoc,base_one]
  exact baseI_origin s hc

omit [Algebra.FiniteType K B] in
theorem Graph.residual_inclusion (hg : Graph F e n α φ (baseMap a (baseI s hc) ι))
    (h : Placement F D e n ρ) (ht : Transfer α)
    (hφ : JetAt φ (mark (baseI_origin s hc) a ι))
    {i : GroupCoord red x →ₐ[K] Piece a ((groupRes redQ z).comp (baseI s hc)) ι}
    (hi : i.comp (groupRes red x) = (down (groupRes redQ z) a (baseI s hc) ι).comp φ)
    (hjet : JetAt i (mark (residual_origin redQ z) a ι))
    (hx : On red x (expPoint red x₀).val)
    (hy₀ : IsConj (expPoint red x₀).val (e.point m₀*n))
    (hz₀ : (expPoint redQ z₀).val = α.point m₀) :
    On redQ z (expPoint redQ z₀).val := by
  let f := baseI s hc
  let p₀ := groupRes redQ z₀
  let p' := groupRes redQ z
  let g := down p' a f ι
  let g₀ := down p₀ a f ι
  let k := mark (residual_origin redQ z) a ι
  let k₀ := mark (residual_origin redQ z₀) a ι
  have hk : k.comp g = mark (baseI_origin s hc) a ι :=
    down_mark p' (baseI_origin s hc) (base_one redQ z)
  have hk₀ : k₀.comp g₀ = k.comp g :=
    (down_mark p₀ (baseI_origin s hc) (base_one redQ z₀)).trans hk.symm
  let := group_domain redQ z₀
  let := group_finite redQ z₀
  let := piece_type (ι := ι) a (p₀.comp f)
  let := piece_domain (ι := ι) (d := a) (residual_origin redQ z₀)
  have h₀ : RingHom.ker (groupRes red x) ≤ RingHom.ker (g₀.comp φ) := by
    intro b hb
    have hb' : groupRes red x₀ b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      ((on_group_ideal red x x₀).mp hx (Ideal.Quotient.eq_zero_iff_mem.mp hb))
    apply detects (K := K)
    intro v
    have hv : (v.comp g₀).comp (baseMap a f ι) =
        (v.comp (baseMap a (p₀.comp f) ι)).comp p₀ := by
      rw [AlgHom.comp_assoc,show g₀ = _ from rfl,down_base,AlgHom.comp_assoc]
    obtain ⟨w,hw⟩ := hg.lands h ht hz₀ hy₀ _ hv
    exact (DFunLike.congr_fun hw b).trans (by rw [AlgHom.comp_apply,hb',map_zero])
  have hsub := branch_inclusion (group_model red x).onto (by rw [hk];exact hφ)
    hjet hi hk₀ h₀
  apply (on_group_ideal redQ z z₀).mpr
  intro b hb
  have hgb : g (baseMap a f ι b) = 0 := by
    change (g.comp (baseMap a f ι)) b = 0
    rw [show g = _ from rfl,down_base,AlgHom.comp_apply,
      show p' b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]
  have hgb₀ : (g₀.comp (baseMap a f ι)) b = 0 := hsub hgb
  rw [show g₀ = _ from rfl,down_base,AlgHom.comp_apply] at hgb₀
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (base_inj (a := a) (ι := ι) (residual_origin redQ z₀) (hgb₀.trans (map_zero _).symm))


end
end PhaseTwo.Interval
