import PhaseTwo.IntervalPair
import PhaseTwo.RepRootInterval

/-! # The two marked representatives in the dominant-root chart -/
namespace PhaseTwo.Slice
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {a b c : F.P} {n y : G.Point K}
open CharTwo.Extension.OrbitGeometry
variable {L : AffineGroup K B} {D : L.Flag} {dL : D.Data}
    {ι : L.Hom G} {e : D.P ≃ₗ[ℤ] F.P}

variable {E : Type} [CommRing E] [Algebra K E] {Q : AffineGroup K C}
    {R : AffineGroup K E} {V : Q.Flag} {W : R.Flag} {dQ : V.Data} {dR : W.Data}
    {j : V.P →ₗ[ℤ] F.P} {ιR : R.Hom Q} {ε : W.P ≃ₗ[ℤ] V.P} {u : V.P ≃ₗ[ℤ] V.P}

variable [CharP K 2] {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {P : LieProjection (subtorus F.T hs) Q}

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C] [Algebra.FiniteType K E] {p : d.RootGroups}
variable {red : G.Reductive} {redQ : Q.Reductive} {x x₀ : Null G} {z z₀ : Null Q}

theorem single_lift (g : d.DominantRoot a) (hp : p.RootSpaces)
    (h : Anti F (reflEquiv d a g.root) n hs)
    {t : G.lie} (ht : t ∈ singlePart d a) (ht' : G.rsq t = 0) :
    let J := transverse (subtorus F.T hs)
    ∃ Y : (Hull.scheme J).lie, (Hull.incl J).tangent Y = t ∧ (Hull.scheme J).rsq Y = 0 := by
  intro J
  have hv : t ∈ subgroupLie J :=
    flat_subcentral hp hs (root_anti_kernel hs g.root h) (single_fixed g hp ht).1.1
  obtain ⟨Y,hY⟩ := (Hull.tangent J).ge hv
  refine ⟨Y,hY,(Hull.incl J).inj_tangent (Hull.onto J) ?_⟩
  rw [maps_square,hY,ht',map_zero]

theorem split_marked (red : G.Reductive) (redQ : Q.Reductive)
    (l : First d w a) (g : d.DominantRoot a) (hp : p.RootSpaces)
    (h : Anti F (reflEquiv d a g.root) n hs) (H : Aligned F hs V j P)
    (pr : Projected d (reflEquiv d a g.root) dQ j) (hu : ∀ t, j (u t) = w (j t))
    (hx₀ : IsConj (expPoint red x₀).val y) (hy : F.Implements y w.toLinearMap)
    (hz₀ : V.Implements (expPoint redQ z₀).val u.toLinearMap) :
    let J := transverse (subtorus F.T hs)
    let ι := Hull.incl J
    ∃ Y : (Hull.scheme J).lie, ι.tangent Y ∈ singlePart d a ∧ (Hull.scheme J).rsq Y = 0 ∧
      (∃ k, x₀.val = localAd k (p.vectors a + ι.tangent Y)) ∧
      (∃ k, z₀.val = localAd k (P.map (ι.tangent Y))) := by
  intro J ι
  have hi := (On.orbit hx₀).square
  obtain ⟨r₁,π₁,h₁,p₁⟩ := plus_exists hy hi
  obtain ⟨r₂,π₂,h₂,p₂⟩ := plus_exists hz₀ (expPoint redQ z₀).property
  obtain ⟨D,dL,e,r,b,_,hx⟩ := moving_cascade red d hx₀ hy p₁
  obtain ⟨W,dR,ε,r',bR,_,hz⟩ := moving_cascade redQ dQ
    (IsConj.refl (expPoint redQ z₀).val) hz₀ p₂
  obtain ⟨t,ht,ht',hx',hz'⟩ := split_pair
    (ι := Hull.incl (transverse (subtorus F.T h₁)))
    (ιR := Hull.incl (transverse (subtorus V.T h₂))) red (central_reductive red d h₁) redQ
    (central_reductive redQ dQ h₂) l g hp h H pr hu (Hull.onto _) (Hull.onto _)
      b r bR r' hx hz
  obtain ⟨Y,hY,hY'⟩ := single_lift g hp h ht ht'
  exact ⟨Y,hY.symm ▸ ht,hY',by rw [show ι = _ from rfl,hY];exact hx',
    by rw [show ι = _ from rfl,hY];exact hz'⟩


end
end PhaseTwo.Slice
