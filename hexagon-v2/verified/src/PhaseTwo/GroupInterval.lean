import PhaseTwo.IntervalTransport

/-!
# Products for all involution orbit closures away from the identity

The group in the local model is the explicit torus quotient of the
centralizer. The ambient and transverse Weyl actions are related on
integral character lattices. For the other residual group and the
central isogeny use the stronger normalizer statement `group_interval`.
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


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}

theorem quotient_interval (d : F.Data)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (hsg : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap) (hk : k.comp (groupRestrict red x) = n.eval)
    (hne : n ≠ 1) :
    let T := subtorus F.T hs
    let J := transverse T
    let Q := quotientGroup (Hull.separating J) (inner_central T)
    ∃ (_ : Algebra.FiniteType K ((Hull.scheme J).rightInvariants (inner T).τ.range))
      (redQ : Q.Reductive),
    ∃ (V : Q.Flag) (dQ : V.Data) (j : V.P →ₗ[ℤ] F.P)
      (u : V.P ≃ₗ[ℤ] V.P) (z : Null Q),
      Projected d w dQ j ∧ ssRank dQ < ssRank d ∧
      (∀ a, w a = -a → v a = -a) ∧
      V.Implements (expPoint redQ z).val u.toLinearMap ∧ OpenAt V (expPoint redQ z).val ∧
      (∀ a, j (u a) = v (j a)) ∧
      ModelAt k (Multiplicity.origin (groupOne redQ z) (p_w d w + r_w w)) := by
  intro T J Q
  obtain ⟨redN,_,_,θ,hθ,f⟩ := h.realize red d hn hi
  let := f.target_finite redN
  obtain ⟨D,dM,ρ,hρ,p,b,dQ,j,pr,_,_,_,m,u,u',z,l,hz,hk'⟩ :=
    group_interval d h hn hi hsg hy hy' hv hk hθ f
  refine ⟨inferInstance,f.target redN,_,dQ,j,u',z,pr,l.smaller hne,l.nested,?_,?_,
    l.projection,hk'⟩
  · rw [hz]; exact l.quotient
  · rw [hz]; exact l.dense

theorem all_group_intervals (d : F.Data) {a : G.Point K}
    (hk : k.comp (groupRestrict red x) = a.eval) (hne : a ≠ 1) :
    ∃ (n y : G.Point K) (w v : F.P ≃ₗ[ℤ] F.P), IsConj a n ∧ OpenAt F n ∧
      F.Implements n w.toLinearMap ∧ IsConj (expPoint red x).val y ∧ OpenAt F y ∧
      F.Implements y v.toLinearMap ∧
    ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
    let T := subtorus F.T hs
    let J := transverse T
    let Q := quotientGroup (Hull.separating J) (inner_central T)
    Anti F w n hs ∧
    ∃ (_ : Algebra.FiniteType K ((Hull.scheme J).rightInvariants (inner T).τ.range))
      (redQ : Q.Reductive),
    ∃ (V : Q.Flag) (dQ : V.Data) (j : V.P →ₗ[ℤ] F.P)
      (u : V.P ≃ₗ[ℤ] V.P) (z : Null Q),
      Projected d w dQ j ∧ ssRank dQ < ssRank d ∧
      (∀ a, w a = -a → v a = -a) ∧
      V.Implements (expPoint redQ z).val u.toLinearMap ∧ OpenAt V (expPoint redQ z).val ∧
      (∀ a, j (u a) = v (j a)) ∧
      ModelAt k (Multiplicity.origin (groupOne redQ z) (p_w d w + r_w w)) := by
  have ha : On red x a := ⟨k,hk⟩
  obtain ⟨n,hc,hi,ho,w,hn,_⟩ := exists_open_normalizer red d a ha.square
  obtain ⟨y,hy,_,hy',v,hv,_⟩ := exists_open_normalizer red d _ (expPoint red x).property
  have hn' : n ≠ 1 := by
    rintro rfl
    obtain ⟨g,hg⟩ := isConj_iff.mp hc.symm
    exact hne (by rw [← hg,mul_one,mul_inv_cancel])
  obtain ⟨s,π,hs,h⟩ := anti_exists hn hi
  have hk' : On red x n := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp hc
    exact ha.conj g
  have hi' := (invol_iff _).mpr hi
  obtain ⟨l,hl⟩ := hk'
  have hsg := (open_label red d hi' hn (open_cell_self ho)).2.2
  obtain ⟨ft,redQ,V,dQ,j,u,z,pr,hr,hs',hq,ho',hu,hm⟩ :=
    quotient_interval d h hn hi' hsg hy hy' hv hl hn'
  exact ⟨n,y,w,v,hc,ho,hn,hy,hy',hv,s,π,hs,h,ft,redQ,V,dQ,j,u,z,pr,hr,hs',hq,ho',hu,
    transport_group hk hl hc hm⟩

end
end PhaseTwo.Interval
