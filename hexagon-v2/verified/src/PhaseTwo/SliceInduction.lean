import PhaseTwo.SliceJoin

/-!
# Local products at all nonidentity marks

Induction is on the semisimple rank of the acting group. At a
nonidentity mark the reduction in one dominant root gives a smaller
group. The two product maps and the integral maps of character
lattices compose in parallel.
-/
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

def AtRank (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (m : ℕ) : Prop :=
    ∀ (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A) (red : G.Reductive) (F : G.Flag) (d : F.Data), ssRank d = m →
    ∀ (x x₀ : Null G) (c : GroupCoord red x →ₐ[K] K) (Lx : Coord x.property →ₐ[K] K)
      (y y₀ : G.Point K) (v v₀ : F.P ≃ₗ[ℤ] F.P)
      (r : ℕ) (τ : F.P →ₗ[ℤ] CharTwo.Lattice r) (hr : Function.Surjective τ),
      Anti F v₀ y₀ hr →
      c.comp (groupRestrict red x) = (expPoint red x₀).val.eval →
      Lx.comp (lieRestrict x) = G.model.atVector x₀.val →
      IsConj (expPoint red x).val y → OpenAt F y → F.Implements y v.toLinearMap →
      IsConj (expPoint red x₀).val y₀ → OpenAt F y₀ → F.Implements y₀ v₀.toLinearMap →
      (expPoint red x₀).val ≠ 1 → Paired d v₀ v hr c Lx

theorem by_rank (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (m : ℕ) : AtRank K m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A _ _ _ G red F d hm x x₀ c Lx y y₀ v v₀ r τ hr a h₀ hl hy hy' hv hy₀ hy₀' hv₀ hne
    obtain ⟨n,w,s,π,hs,h,hn,hi,_,θ,f,_,V,dQ,j,u,u₀,z,z₀,pr,hlt,hne',
        hu,ho,hu₀,ho₀,hp,hp₀,hj,hV,b,Lz,hb,hl',hg,hg'⟩ :=
      one_step d h₀ hl hy hy' hv hy₀ hy₀' hv₀ hne
    let T := subtorus F.T hs
    let Q := residual T
    let redN := central_reductive red d hs
    let := f.target_finite redN
    let redQ := f.target redN
    have hw := weyl_of_normalizer red d hn ((invol_iff _).mp hi)
    have hw₀ := weyl_of_normalizer red d hv₀ ((invol_iff _).mp (On.orbit hy₀).square)
    have hiz := (invol_iff _).mp (expPoint redQ z₀).property
    have hwz := weyl_of_normalizer redQ dQ hu₀ hiz
    obtain ⟨t,δ,ht,h₂⟩ := anti_exists hu₀ hiz
    obtain ⟨i,hi'⟩ := residual_iteration hw hw₀ h f pr hne' hp₀ hj hV h₂ a
    apply join_models red redQ hw hw₀ hwz h a h₂ pr hne' hp hp₀ i hi' hg hg'
    by_cases hz : (expPoint redQ z₀).val = 1
    · exact vertex_models dQ hb hl' h₂ hu₀ hu ho hz
    exact ih (ssRank dQ) (hlt.trans_eq hm) _ Q redQ V dQ rfl z z₀ b Lz _ _ u u₀ t δ ht h₂
      hb hl' (IsConj.refl _) ho hu (IsConj.refl _) ho₀ hu₀ hz

theorem paired_models (d : F.Data) (a : Anti F v₀ y₀ hr)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hy₀ : IsConj (expPoint red x₀).val y₀) (hy₀' : OpenAt F y₀)
    (hv₀ : F.Implements y₀ v₀.toLinearMap) (hne : (expPoint red x₀).val ≠ 1) :
    Paired d v₀ v hr c Lx :=
  by_rank K (ssRank d) A G red F d rfl x x₀ c Lx y y₀ v v₀ r τ hr a h₀ hl
    hy hy' hv hy₀ hy₀' hv₀ hne


end
end PhaseTwo.Slice
