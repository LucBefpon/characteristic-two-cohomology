import PhaseTwo.IntervalGraph

/-!
# Recovering the open label on every dense open of the passing closure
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

variable {P : Type} [CommRing P] [Algebra K P] [Algebra.FiniteType K P]
    {φ : G.Involutions →ₐ[K] P} {b : Q.Involutions →ₐ[K] P} {o : P →ₐ[K] K}
    {p : GroupCoord red x →ₐ[K] K}

omit [Algebra.FiniteType K C] in
theorem Graph.meets (hg : Graph F e n α φ b) (h : Placement F D e n ρ)
    (redM : M.Reductive) (dM : D.Data)
    (hy : IsConj (expPoint red x).val y) (ho : OpenAt F y)
    (hφ : JetAt φ o) (he : o.comp φ = p.comp (groupRes red x))
    {a : GroupCoord red x} (ha : a ≠ 0) :
    ∃ (v : P →ₐ[K] K) (w : GroupCoord red x →ₐ[K] K) (m : M.Point K)
      (u : D.P ≃ₗ[ℤ] D.P) (t : Q.Point K),
      v.comp φ = w.comp (groupRes red x) ∧ w a ≠ 0 ∧
      Label F D e n y m u ∧ (v.comp b).comp (Inversion.restrict Q.σ) = t.eval ∧
      IsConj (α.point m) t := by
  let := group_domain red x
  let := group_finite red x
  obtain ⟨v,w,hv,⟨g,hg',hw⟩,ha'⟩ := meet_dense hφ (group_model red x).onto he _
    (open_dense red x hy ho) ha
  obtain ⟨m,z,hi,hq,hz,huz⟩ := hg v
  rw [hv] at hz
  have he' : z = g*y*g⁻¹ := Point.ext (hz.symm.trans hw)
  have hu : UpperConj F y (e.point m*n) := (show UpperConj F y z from
    ⟨g,hg',he'.symm⟩).trans huz.symm
  obtain ⟨m',u,l,hm⟩ := pick h redM dM ho hu hi
  exact ⟨v,w,m',u,α.point m,hv,ha',l,hq,push_conj α hm.symm⟩

theorem Graph.sweeps (hg : Graph F e n α φ b) (h : Placement F D e n ρ)
    (d : F.Data) (redM : M.Reductive) (dM : D.Data)
    (hy : IsConj (expPoint red x).val y) (ho : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hφ : JetAt φ o) (he : o.comp φ = p.comp (groupRes red x))
    (l : Label F D e n y m u) (hz : (expPoint redQ z).val = α.point m)
    {a : GroupCoord red x} (ha : a ≠ 0) :
    ∃ (v : P →ₐ[K] K) (w : GroupCoord red x →ₐ[K] K) (q : GroupCoord redQ z →ₐ[K] K),
      v.comp φ = w.comp (groupRes red x) ∧ v.comp b = q.comp (groupRes redQ z) ∧ w a ≠ 0 := by
  obtain ⟨v,w,m',u',t,h₁,h₂,l',h₃,h₄⟩ := hg.meets h redM dM hy ho hφ he ha
  have hm := same_label h red d redM dM ho hv l l'
  have hc : IsConj (expPoint redQ z).val t := hz.symm ▸ (push_conj α hm).trans h₄
  obtain ⟨q,hq⟩ := On.orbit hc
  refine ⟨v,w,q,h₁,AlgHom.ext fun f => ?_,h₂⟩
  obtain ⟨f,rfl⟩ := Inversion.restrict_surjective Q.σ f
  exact DFunLike.congr_fun (h₃.trans hq.symm) f

end
end PhaseTwo.Interval
