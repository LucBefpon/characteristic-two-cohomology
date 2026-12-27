import PhaseTwo.IntervalOrbit

/-! # Residual model at any nested marked orbit -/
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

variable {c : GroupCoord red x →ₐ[K] K}

theorem Graph.nested_product (hg : Graph F e n α φ (baseMap a (baseI s hc) ι))
    (h : Placement F D e n ρ) (d : F.Data) (redM : M.Reductive) (dM : D.Data)
    (ht : Transfer α) (hy : IsConj (expPoint red x).val y) (ho : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hφ : JetAt φ (mark (baseI_origin s hc) a ι))
    (he : (mark (baseI_origin s hc) a ι).comp φ = p.comp (groupRes red x))
    (l : Label F D e n y m u) (hz : (expPoint redQ z).val = α.point m)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hy₀ : IsConj (expPoint red x₀).val (e.point m₀*n))
    (hz₀ : (expPoint redQ z₀).val = α.point m₀)
    {j : ℕ} (hcount : Fintype.card (ι ⊕ Fin r) = j) :
    ∃ b : GroupCoord redQ z →ₐ[K] K, b.comp (groupRestrict redQ z) =
      (expPoint redQ z₀).val.eval ∧ ModelAt c (origin b j) := by
  let Q := quotientGroup s hc
  let f := baseI s hc
  let g := groupRes redQ z
  let ψ := g.comp f
  let k := groupOne redQ z
  let hbase := baseI_origin s hc
  have he' : k.comp g = atIdentity Q := by
    apply AlgHom.ext
    intro b
    obtain ⟨c,rfl⟩ := Inversion.restrict_surjective Q.σ b
    exact groupOne_apply redQ z c
  have hk : k.comp ψ = N.ε.comp (N.rightInvariants T.τ.range).val := by
    rw [show ψ = _ from rfl,← AlgHom.comp_assoc,he']
    exact hbase
  let := group_domain redQ z
  let := group_finite redQ z
  let : Algebra.FiniteType K Q.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective Q.σ)
  let := piece_type (ι := ι) a f
  let := piece_type (ι := ι) a ψ
  let := piece_domain (ι := ι) (d := a) hk
  have hdown : (mark hk a ι).comp (down g a f ι) = mark hbase a ι :=
    down_mark g hbase he'
  obtain ⟨i,hi,_,_,hjet⟩ := hg.restriction h d redM dM ht hy ho hv hφ he l hz
    (down_surj g (group_model redQ z).onto) hdown
    ⟨baseMap a ψ ι,down_base g⟩ (fun v w => down_lift g v w)
  exact hg.move h ht hφ hi hjet h₀ hy₀ hz₀ hcount

end
end PhaseTwo.Interval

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


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}
variable {x₀ : Null G} {c : GroupCoord red x →ₐ[K] K}

theorem normalizer_moved (d : F.Data)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (hsg : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap) (hk : k.comp (groupRestrict red x) = n.eval)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ)
    {D : (Hull.scheme (fixed θ)).Flag} (dM : D.Data) {ρ : F.P →ₗ[ℤ] D.P}
    (hplaced : Placement F D
      ((Hull.incl (transverse (subtorus F.T hs))).comp (Hull.incl (fixed θ))) n ρ) :
    let T := subtorus F.T hs
    let J := transverse T
    let M := Hull.scheme (fixed θ)
    let e := (Hull.incl J).comp (Hull.incl (fixed θ))
    let redN := central_reductive red d hs
    let sep := Hull.separating J
    let Q := quotientGroup sep f.central
    letI := f.target_finite redN
    let redQ := f.target redN
    ∀ (m : M.Point K) (u : D.P ≃ₗ[ℤ] D.P), Label F D e n y m u →
      ∀ z : Null Q, (expPoint redQ z).val = (f.map sep).point m →
        ∀ (m₀ : M.Point K), IsConj (expPoint red x₀).val (e.point m₀*n) →
          ∀ z₀ : Null Q, (expPoint redQ z₀).val = (f.map sep).point m₀ →
            ∃ b : GroupCoord redQ z →ₐ[K] K, b.comp (groupRestrict redQ z) =
              (expPoint redQ z₀).val.eval ∧ ModelAt c (origin b (p_w d w + r_w w)) := by
  intro T J M e redN sep Q redQ
  let := f.target_finite redN
  obtain ⟨a⟩ := frame_exists (inner T)
  obtain ⟨l⟩ := coordinates a (baseI sep f.central) (movedOrbits d w)
  obtain ⟨U,hU,hu⟩ := axes_of_signs red d h hn hi hsg
  obtain ⟨φ,hφ,hm,hjet⟩ := full_piece redN hi hθ f hu l
  have ht (t) (ht : t ∈ (inner T).τ.range) : (Hull.incl J).point t ∈ F.plus := by
    rw [inner_range] at ht
    change (Hull.incl J).point t ∈ T.τ.range at ht
    obtain ⟨b,hb⟩ := ht
    exact F.torus_plus ⟨_,(subtorus_at F.T hs b).symm.trans hb⟩
  have hg := graph hθ f ht hU l hφ
  have he := hm.trans (on_involution hk hi).symm
  intro m u hl z hz m₀ hy₀ z₀ hz₀
  exact hg.nested_product hplaced d (f.source redN) dM (transfer sep f) hy hy' hv
    hjet he hl hz h₀ hy₀ hz₀ (Chart.count h (weyl_of_normalizer red d hn ((invol_iff _).mp hi)))

end
end PhaseTwo.Interval
