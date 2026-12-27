import PhaseTwo.ManuscriptOrbitModelsMarks

/-!
# Corollary 9.1 for the two invariant spectra in an adapted chamber

Apply the interval chart to the orbit of the longest element. Both
ends are full invariant rings, including the fixed subgroup before its
central quotient. The marked Lie point can be any representative of
the paired orbit.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Models

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}

open _root_.PhaseTwo.EtaleNeighborhood _root_.PhaseTwo.Spectrum

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {redM : M.Reductive}
    {zM : Null M} {i : ℕ}

def Invariant (red : G.Reductive) (hi : n^2 = 1) (b : Null G) (redM : M.Reductive)
    (i : ℕ) : Prop :=
  SchemeModelAt (tateMark n hi) (origin (tateMark (1 : M.Point K) (one_pow _)) i) ∧
  SchemeModelAt (extMark red b) (origin (extMark redM ⟨0,M.local_rsq_zero⟩) i)

theorem invariant (ha : Function.Bijective (groupRes red a))
    (hz : Function.Bijective (groupRes redM zM)) (hi : n^2 = 1)
    (ht : t.comp (groupRestrict red a) = n.eval)
    (hp : ModelAt (groupMark t) (origin (groupMark (groupOne redM zM)) i))
    (hc : IsConj (expPoint red b).val n) : Invariant red hi b redM i := by
  let := (group_properties red a).1
  let := (group_properties redM zM).1
  have h₁ : (groupOne redM zM).comp (groupRestrict redM zM) = (1 : M.Point K).eval :=
    AlgHom.ext fun x => groupOne_apply redM zM x
  have h₀ : (groupOne redM zM).comp (groupRestrict redM zM) =
      (expPoint redM ⟨0,M.local_rsq_zero⟩).val.eval := by
    rw [expPoint_zero]
    exact h₁
  obtain ⟨c,hc'⟩ := denseMark red ha (expPoint red b).property
  exact ⟨change_marks (tate_chart ha hi ht) (tate_chart hz (one_pow _) h₁) hp,
    change_marks (ext_chart ha hc') (ext_chart hz h₀) (Spectrum.transport hc' ht hc hp)⟩

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}

theorem adapted_invariant (red : G.Reductive) (d : F.Data)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (hsg : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ) :
    let redN := central_reductive red d hs
    let redM := f.source redN
    ∀ b : Null G, IsConj (expPoint red b).val n →
      Invariant red hi b redM (p_w d w + r_w w) := by
  intro redN redM
  let := f.target_finite redN
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨hr,_⟩ := r.manuscript red
  have hv := (r.formulas red).representative
  have ho := open_longest red hv hr
  let x := psiPoint red ⟨r.n,hr⟩
  have hx : (expPoint red x).val = r.n := congrArg Subtype.val (expPoint_psiPoint red _)
  have hy : IsConj (expPoint red x).val r.n := by rw [hx]
  have ha := longest_bijective red d x (by rw [hx]; exact hv)
  obtain ⟨k,hk⟩ := denseMark red ha hi
  obtain ⟨D,dM,ρ,hρ,p,b,dQ,j,pr,hj,hj',hρj,m,u,u',z,lab,hz,hprod⟩ :=
    group_interval d h hn hi hsg hy ho hv hk hθ f
  let zM := psiPoint redM ⟨m,(invol_iff _).mpr lab.label.inv⟩
  have hm : (expPoint redM zM).val = m := congrArg Subtype.val (expPoint_psiPoint redM _)
  have hp := invariant_product d h hn hi hsg hy ho hv hk hθ f p b lab hz hm
  have hw := weyl_of_normalizer red d hn ((invol_iff _).mp hi)
  have hv' := weyl_of_normalizer red d hv ((invol_iff _).mp hr)
  have hu := residual_longest red redM b hw hv' lab.label.imp lab.nested lab.restriction
  have hm' := longest_bijective redM dM zM (by rw [hm,← hu]; exact lab.label.imp)
  exact fun _ hc => invariant ha hm' hi hk hp hc

end PhaseTwo.ManuscriptOrbit.Models
