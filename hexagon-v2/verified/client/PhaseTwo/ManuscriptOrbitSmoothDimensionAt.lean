import PhaseTwo.ManuscriptOrbitSmoothDimensions

/-!
# Chamber independence of the residual dimensions

Use the actual Krull dimension of each cone to pass from the adapted
chamber to any fixed bases for the residual root data.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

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
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}

theorem adapted_dimensions (red : G.Reductive) (d : F.Data)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (hsg : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ) :
    let M := Hull.scheme (fixed θ)
    let Q := quotientGroup (Hull.separating (transverse (subtorus F.T hs))) f.central
    letI := f.target_finite (central_reductive red d hs)
    ∃ i : ℕ, ringKrullDim M.Cone = i ∧ ringKrullDim Q.Cone = i ∧
      i + (p_w d w + r_w w) = d.D := by
  intro M Q
  let redN := central_reductive red d hs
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
  obtain ⟨hM,hQ⟩ := residual_dimensions red (f.source redN) (f.target redN) hn
    ((invol_iff _).mp hi) hv ((invol_iff _).mp hr) p b pr lab
  refine ⟨dM.D,(dimensions (f.source redN) dM).2.1,?_,hM⟩
  exact (dimensions (f.target redN) dQ).2.1.trans
    (congrArg Nat.cast (Nat.add_right_cancel (hQ.trans hM.symm)))

theorem dimension_at (red : G.Reductive) (d : F.Data)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ) :
    let M := Hull.scheme (fixed θ)
    let Q := quotientGroup (Hull.separating (transverse (subtorus F.T hs))) f.central
    ∀ {D : M.Flag} (dM : D.Data) {V : Q.Flag} (dQ : V.Data),
      dM.D + (p_w d w + r_w w) = d.D ∧ dQ.D + (p_w d w + r_w w) = d.D := by
  have hw := weyl_of_normalizer red d hn ((invol_iff _).mp hi)
  obtain ⟨P,N,hP,hN,he,d',hsg,_,hp⟩ := chamber_signs red d hw
  let D := chamber F hP hN he
  have h' : Anti D w n hs := ⟨h.kernel,h.inverse,h.difference⟩
  intro M Q D' dM V dQ
  let redN := central_reductive red d hs
  let := f.target_finite redN
  obtain ⟨i,hM,hQ,hi'⟩ := adapted_dimensions red d' h' hn hi hsg hθ f
  have hd : d'.D = d.D :=
    Nat.cast_injective <| (dimensions red d').2.1.symm.trans (dimensions red d).2.1
  have hdM : dM.D = i :=
    Nat.cast_injective <| (dimensions (f.source redN) dM).2.1.symm.trans hM
  have hdQ : dQ.D = i :=
    Nat.cast_injective <| (dimensions (f.target redN) dQ).2.1.symm.trans hQ
  rw [hdM,hdQ,← hp,← hd]
  exact ⟨hi',hi'⟩

end PhaseTwo.ManuscriptOrbit.Smooth
