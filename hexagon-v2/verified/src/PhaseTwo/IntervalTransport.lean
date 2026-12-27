import PhaseTwo.IntervalBasis

/-!
# Change of marked point by conjugation on the actual closure rings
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


open CharTwo.Extension.Splitting

variable {k : GroupCoord red x →ₐ[K] K} {a : G.Point K}
    {l : Coord x.property →ₐ[K] K} {b : Null G} {q : B →ₐ[K] K}

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem jet_action (Y : G.AlgebraAction B) (g : G.Point K) (q : B →ₐ[K] K) :
    JetAt (Y.act g) q := by
  let e := AlgEquiv.ofAlgHom (Y.act g) (Y.act g⁻¹)
    (by rw [← Y.act_mul,mul_inv_cancel,Y.act_one])
    (by rw [← Y.act_mul,inv_mul_cancel,Y.act_one])
  exact JetAt.of_equiv e q

theorem group_mark (g : G.Point K) (hk : k.comp (groupRestrict red x) = a.eval) :
    (k.comp ((groupAction red x).act g⁻¹)).comp (groupRestrict red x) = (g*a*g⁻¹).eval := by
  have hi := On.square (red := red) (x := x) (n := a) ⟨k,hk⟩
  have hi' := On.square ((On.conj (red := red) (x := x) (n := a) ⟨k,hk⟩) g)
  apply AlgHom.ext
  intro r
  change k ((groupAction red x).act g⁻¹ (groupRes red x (Inversion.restrict G.σ r))) = _
  rw [Equivariant.on_act (group_model red x).equiv,← AlgHom.comp_apply,on_involution hk hi,
    ← AlgHom.comp_apply,← involutionEval_translate red.smooth hi hi' g rfl,
    involutionEval_restrict]

theorem lie_mark (red : G.Reductive) (g : G.Point K)
    (hl : l.comp (lieRestrict x) = G.model.atVector b.val) :
    (l.comp ((closureAction red.smooth x.property).act g⁻¹)).comp (lieRestrict x) =
      G.model.atVector (tr b g).val := by
  have ht : l.comp (quotient x.property) = coneEval b.val b.property := by
    apply AlgHom.ext
    intro r
    obtain ⟨t,rfl⟩ := G.polyD.restrict_surjective r
    exact DFunLike.congr_fun hl t
  apply AlgHom.ext
  intro r
  change l ((closureAction red.smooth x.property).act g⁻¹
    (quotient x.property (G.polyD.restrict r))) = _
  rw [Equivariant.on_act (cone_model red.smooth x.property).equiv,← AlgHom.comp_apply,ht,
    ← AlgHom.comp_apply,← coneEval_translate red.smooth b.val b.property g (tr b g).property rfl]
  rfl

theorem transport_group (hk : k.comp (groupRestrict red x) = a.eval)
    {k' : GroupCoord red x →ₐ[K] K} (hk' : k'.comp (groupRestrict red x) = n.eval)
    (hc : IsConj a n) (h : ModelAt k' q) : ModelAt k q := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc.symm
  exact h.target_jet (jet_action (groupAction red x) g⁻¹ k') (on_unique (group_mark g hk') hk)

theorem transport_lie (red : G.Reductive) {b' : Null G}
    (hl : l.comp (lieRestrict x) = G.model.atVector b.val)
    {l' : Coord x.property →ₐ[K] K} (hl' : l'.comp (lieRestrict x) = G.model.atVector b'.val)
    (g : G.Point K) (hg : (tr b' g).val = b.val) (h : ModelAt l' q) : ModelAt l q := by
  apply h.target_jet (jet_action (closureAction red.smooth x.property) g⁻¹ l')
  have he := lie_mark red g hl'
  rw [hg,← hl] at he
  apply AlgHom.ext
  intro r
  obtain ⟨t,rfl⟩ := lie_surj x r
  exact DFunLike.congr_fun he t

end
end PhaseTwo.Interval
