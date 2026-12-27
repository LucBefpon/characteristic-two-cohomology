import PhaseTwo.IntervalAction

/-!
# Nesting of the moving spaces and compatibility of the two residual labels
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

variable [Algebra.FiniteType K C] {Q : AffineGroup K C} {α : M.Hom Q}
    {redM : M.Reductive} {redQ : Q.Reductive} {z : Null Q}


variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {hρ : Function.Surjective ρ} {V : Q.Flag} {dQ : V.Data}
    {j : V.P →ₗ[ℤ] F.P} {u' : V.P ≃ₗ[ℤ] V.P}

omit [Algebra.FiniteType K B] in
theorem Label.nested (l : Label F D e n y m u) (red : G.Reductive) (d : F.Data)
    (h : Anti F w n hs) (p : Plus F w n hρ) (he : FixedEmbedding F n hs e)
    (hp : Placement F D e n ρ) (ho : OpenAt F y)
    (hv : F.Implements y v.toLinearMap) (hn : F.Implements n w.toLinearMap) :
    ∀ a, w a = -a → v a = -a := by
  intro a ha
  have hv₁ := hp.restrict red d ho hv l.imp l.upper a
  have h₀ := (p.kernel a).mpr ha
  have hv₂ := he.anti_action (l.ambient red d hp ho hv hn) (w a)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,p.reverse h] at hv₂
  apply p.injective h
  change (ρ (v a),π (v a)) = (ρ (-a),π (-a))
  rw [hv₁,h₀,map_zero,hv₂,map_neg,map_neg,h₀,neg_zero]

structure Matched (d : F.Data) (w v : F.P ≃ₗ[ℤ] F.P) (n y : G.Point K) (e : M.Hom G)
    (α : M.Hom Q) (dM : D.Data) (dQ : V.Data) (ρ : F.P →ₗ[ℤ] D.P) (j : V.P →ₗ[ℤ] F.P)
    (m : M.Point K) (u : D.P ≃ₗ[ℤ] D.P) (u' : V.P ≃ₗ[ℤ] V.P) : Prop where
  label : Label F D e n y m u
  ambient : F.Implements (e.point m) (w.symm.trans v).toLinearMap
  quotient : V.Implements (α.point m) u'.toLinearMap
  dense : OpenAt V (α.point m)
  restriction : ∀ a, ρ (v a) = u (ρ a)
  projection : ∀ a, j (u' a) = v (j a)
  nested : ∀ a, w a = -a → v a = -a
  rank : ssRank dM = ssRank dQ
  smaller : n ≠ 1 → ssRank dQ < ssRank d
  count : p_w d w + dQ.N = d.N

omit [Algebra.FiniteType K B] [Algebra.FiniteType K C] in
theorem Label.matching (l : Label F D e n y m u) (red : G.Reductive)
    (h : Anti F w n hs) (p : Plus F w n hρ) (he : FixedEmbedding F n hs e)
    (b : FixedBase d w e dM ρ) (pr : Projected d w dQ j)
    (r : Residual.Transfer D V α (ρ.comp j)) (hp : Placement F D e n ρ)
    (ho : OpenAt F y) (hv : F.Implements y v.toLinearMap) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ht : V.plus = D.plus.map α.point) (tr : Transfer α) :
    ∃ u', Matched d w v n y e α dM dQ ρ j m u u' := by
  obtain ⟨u',hu',hju⟩ := l.project red h p he b pr r hp ho hv hn
  obtain ⟨rank,_⟩ := root_structure K G red F d
  exact ⟨u',l,l.ambient red d hp ho hv hn,hu',tr.openAt ht l.dense,
    hp.restrict red d ho hv l.imp l.upper,hju,l.nested red d h p he hp ho hv hn,
    (b.rank p).trans pr.rank.symm,
    fun hne => pr.rank_lt red hn (nontrivial red d hn hi hne),pr.count rank.support.signed⟩

end
end PhaseTwo.Interval
