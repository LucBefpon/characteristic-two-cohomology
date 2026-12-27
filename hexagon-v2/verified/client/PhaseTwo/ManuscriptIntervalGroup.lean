import PhaseTwo.ManuscriptIntervalProduct

/-! # Corollary 9.4. The ordinary group chart and its actual restriction -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Interval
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

omit [Fintype ι] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem map_change (g : A →ₐ[K] B) :
    MvPolynomial.mapAlgHom (σ := ι ⊕ Fin r) g = changeBase g ι r := by
  apply poly_ext
  · intro b
    rw [MvPolynomial.mapAlgHom_apply,MvPolynomial.map_C,change_C]
    rfl
  intro t
  rw [MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,change_X]

theorem group_diagram (hg : Graph F e n α φ (baseMap a (baseI s hc) ι))
    (h : Placement F D e n ρ) (d : F.Data) (redM : M.Reductive) (dM : D.Data)
    (ht : Transfer α) (hy : IsConj (expPoint red x).val y) (ho : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hφ : JetAt φ (mark (baseI_origin s hc) a ι))
    (he : (mark (baseI_origin s hc) a ι).comp φ = p.comp (groupRes red x))
    (l : Label F D e n y m u) (hz : (expPoint redQ z).val = α.point m)
    {j : ℕ} (hcount : Fintype.card (ι ⊕ Fin r) = j) :
    Restricts (groupRes red x) (groupRes redQ z) p (groupOne redQ z) j := by
  let Q := quotientGroup s hc
  let f := baseI s hc
  let g := groupRes redQ z
  let ψ := g.comp f
  let k := groupOne redQ z
  let h₀ := baseI_origin s hc
  have he' : k.comp g = atIdentity Q := by
    apply AlgHom.ext
    intro b
    obtain ⟨c,rfl⟩ := Inversion.restrict_surjective Q.σ b
    exact groupOne_apply redQ z c
  have hk : k.comp ψ = N.ε.comp (N.rightInvariants T.τ.range).val := by
    rw [show ψ = _ from rfl,← AlgHom.comp_assoc,he']
    exact h₀
  let := group_domain redQ z
  let := group_finite redQ z
  let : Algebra.FiniteType K Q.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective Q.σ)
  let := piece_type (ι := ι) a f
  let := piece_type (ι := ι) a ψ
  let := piece_domain (ι := ι) (d := a) hk
  have hdown : (mark hk a ι).comp (down g a f ι) = mark h₀ a ι :=
    down_mark g h₀ he'
  obtain ⟨i,heq,hi,_,hjet⟩ := hg.restriction h d redM dM ht hy ho hv hφ he l hz
    (down_surj g (group_model redQ z).onto) hdown
    ⟨baseMap a ψ ι,down_base g⟩ (fun v w => down_lift g v w)
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := group_finite red x
  refine reindex hcount (group_model red x).onto (group_model redQ z).onto
    (down_surj g (group_model redQ z).onto) (.away _) (.away _) heq ?_
    (by rwa [hdown]) hjet hi (mark_embed hk)
  rw [map_change]
  exact (down_embed g).symm

end
end PhaseTwo.ManuscriptInterval
