import PhaseTwo.IntervalInclusion
import PhaseTwo.IntervalMove

/-!
# The group product along a nested orbit

Move in the residual closure along the section with vanishing
outer variables and torus units one. The graph sends every point
above the marked orbit to the corresponding ambient orbit.
-/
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
    {b : GroupCoord redQ z →ₐ[K] K}
    {i : GroupCoord red x →ₐ[K] Piece a ((groupRes redQ z).comp (baseI s hc)) ι}

omit [Fintype ι] [Algebra.FiniteType K B] in
theorem Graph.over_orbit (hg : Graph F e n α φ (baseMap a (baseI s hc) ι))
    (h : Placement F D e n ρ) (ht : Transfer α)
    (hi : i.comp (groupRes red x) = (down (groupRes redQ z) a (baseI s hc) ι).comp φ)
    (hy₀ : IsConj (expPoint red x₀).val (e.point m₀*n))
    (hz₀ : (expPoint redQ z₀).val = α.point m₀)
    {t : Piece a ((groupRes redQ z).comp (baseI s hc)) ι →ₐ[K] K}
    (hw : t.comp (embed a ((groupRes redQ z).comp (baseI s hc)) ι) = originAt b ι r)
    {q : (quotientGroup s hc).Point K}
    (hb : b.comp (groupRestrict redQ z) = q.eval)
    (hq : IsConj (expPoint redQ z₀).val q) :
    ∃ y : G.Point K, (t.comp i).comp (groupRestrict red x) = y.eval ∧
      IsConj (expPoint red x₀).val y := by
  let f := baseI s hc
  let p' := groupRes redQ z
  let g := down p' a f ι
  obtain ⟨m',y',_,he,hy,hu⟩ := hg (t.comp g)
  have hb' : t.comp (baseMap a (p'.comp f) ι) = b := by
    rw [baseMap,← AlgHom.comp_assoc,hw,originAt,poly_constants]
  have hp' : (t.comp g).comp (baseMap a f ι) = b.comp p' := by
    rw [AlgHom.comp_assoc,show g = _ from rfl,down_base,← AlgHom.comp_assoc,hb']
  rw [hp'] at he
  have hm : q = α.point m' := Point.ext (hb.symm.trans he)
  have hc : IsConj m₀ m' := by
    rw [hz₀,hm] at hq
    obtain ⟨l,hl⟩ := isConj_iff.mp hq
    obtain ⟨l,rfl⟩ := ht.pts.surjective l
    exact isConj_iff.mpr ⟨l,ht.pts.injective (by rw [map_mul,map_mul,map_inv,hl])⟩
  refine ⟨y',?_,(hy₀.trans (h.conj hc)).trans hu.conj⟩
  rw [groupRestrict,← AlgHom.comp_assoc,AlgHom.comp_assoc t i,hi,← AlgHom.comp_assoc]
  exact hy

omit [Algebra.FiniteType K B] in
theorem Graph.move (hg : Graph F e n α φ (baseMap a (baseI s hc) ι))
    (h : Placement F D e n ρ) (ht : Transfer α)
    (hφ : JetAt φ (mark (baseI_origin s hc) a ι))
    (hi : i.comp (groupRes red x) = (down (groupRes redQ z) a (baseI s hc) ι).comp φ)
    (hjet : JetAt i (mark (residual_origin redQ z) a ι))
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hy₀ : IsConj (expPoint red x₀).val (e.point m₀*n))
    (hz₀ : (expPoint redQ z₀).val = α.point m₀)
    {j : ℕ} (hcount : Fintype.card (ι ⊕ Fin r) = j) :
    ∃ b : GroupCoord redQ z →ₐ[K] K, b.comp (groupRestrict redQ z) =
      (expPoint redQ z₀).val.eval ∧ ModelAt c (origin b j) := by
  let := group_finite red x
  let := group_finite redQ z
  let := piece_type (ι := ι) a ((groupRes redQ z).comp (baseI s hc))
  have hr := hg.residual_inclusion h ht hφ hi hjet ⟨c,h₀⟩ hy₀ hz₀
  obtain ⟨t,ht',ht''⟩ := jet_open hjet
  obtain ⟨b,hb,hb'⟩ := open_move (mark_embed (residual_origin redQ z)) t ht'
  obtain ⟨u,q,hu,hq,hu'⟩ := group_meet hr b hb
  obtain ⟨w,hw,hw'⟩ := hb' u hu'
  obtain ⟨y,hy,hy'⟩ := hg.over_orbit h ht hi hy₀ hz₀ hw hu hq
  obtain ⟨b,hb⟩ := hr
  refine ⟨b,hb,group_transport_source hb hu hq (transport_group h₀ hy hy' ?_)⟩
  exact count_model ⟨_,w,i,hw,rfl,ht'' _ hw'⟩ hcount


end
end PhaseTwo.Interval
