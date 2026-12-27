import FrobBridgeLinks
import FrobBridgeInvariant
import FrobBridgeChoices

/-! On each actual pair, retain both orbit applications and their
comparison over the original untwisted invariant rings. -/
namespace FrobBridge
open Char2Atlas QuotAtlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def ambientChange (red : G.Reductive) : coneM red ≃ₐ[K] involutionM red :=
  (coneV red).symm.trans (involutionV red)

theorem change_apply (red : G.Reductive) (a : Untwist K G.T) :
    ambientChange red (coneV red a) = involutionV red a :=
  congrArg (involutionV red) ((coneV red).symm_apply_apply a)

variable [IsAlgClosed K]

theorem restriction_square (red : G.Reductive) (x : Null G)
    {e : Untwist K (lieRing red x) ≃ₐ[K] Untwist K (groupRing red x)}
    (he : e.toAlgHom.comp (lieU red x) = groupU red x) :
    e.toAlgHom.comp (coneRestriction red x) =
      (involutionRestriction red x).comp (ambientChange red).toAlgHom := by
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := (coneV red).surjective z
  change e.toAlgHom (lieU red x (cupMap red a)) =
    involutionRestriction red x (ambientChange red (coneV red a))
  rw [change_apply]
  exact (DFunLike.congr_fun he (cupMap red a)).trans
    (DFunLike.congr_fun (restriction_group red x) a).symm

theorem base_at_mark [Algebra.FiniteType K B] (red : G.Reductive)
    {Y : G.AlgebraAction B} {y : B →ₐ[K] K} {g : G.Point K} {n : ℕ}
    (r : Y.OrbitRow (PhaseTwo.Rep.move Y y g) (AlgHom.id K Y.firstInvariants) F n)
    {V : Untwist K Y.firstInvariants →+ Untwist K Y.firstInvariants}
    (h : OnCharts d (firstUntwist Y red.smooth) V) :
    Base.Splits d (firstUntwist Y red.smooth) V := by
  let := source_domain red r
  let := source_finite red r
  let := source_normal red r
  exact (simultaneous red (Atlas.splitting red h)).base

abbrev coneActionM (red : G.Reductive) := firstUntwist (G.coneAction red.smooth) red.smooth
abbrev involutionActionM (red : G.Reductive) :=
  firstUntwist (G.involutionAction red.smooth) red.smooth

def RealizedPair (red : G.Reductive) (d : F.Data) (D : Untwist K G.H →+ Untwist K G.H)
    {P : coneM red →+ coneM red} {Q : involutionM red →+ involutionM red}
    (b : Base.Splits d (coneActionM red) P) (c : Base.Splits d (involutionActionM red) Q)
    (x : Null G) : Prop :=
  let L := firstUntwist (lieAct red x) red.smooth
  let I := firstUntwist (groupAction red x) red.smooth
  let p := coneRestriction red x
  let q := involutionRestriction red x
  ∃ (V : Untwist K (lieRing red x) →+ Untwist K (lieRing red x))
    (W : Untwist K (groupRing red x) →+ Untwist K (groupRing red x))
    (e : Untwist K (lieRing red x) ≃ₐ[K] Untwist K (groupRing red x)),
    (∀ a, V (lieU red x a) = lieU red x (D a)) ∧
    (∀ a, W (groupU red x a) = groupU red x (D a)) ∧
    (∀ a, W (e a) = e (V a)) ∧ e.toAlgHom.comp (lieU red x) = groupU red x ∧
    Function.Surjective p ∧ Function.Surjective q ∧
    (∀ z, V (p z) = p (P z)) ∧ (∀ z, W (q z) = q (Q z)) ∧
    e.toAlgHom.comp p = q.comp (ambientChange red).toAlgHom ∧
    OnCharts d L V ∧ OnCharts d I W ∧
    ∃ (hm : Matched L I (lieRoot red x) (groupRoot red x) e)
      (bl : Base.Splits d L V) (bi : Base.Splits d I W)
      (l : SourceAndTargets red d L (lieRoot red x) V (orbits L))
      (i : SourceAndTargets red d I (groupRoot red x) W (orbits I)),
      Attached p b bl l ∧ Attached q c bi i ∧ Linked p q (ambientChange red) hm b c l i

theorem realize_pair (red : G.Reductive)
    {C : Untwist K G.T →+ Untwist K G.T} {D : Untwist K G.H →+ Untwist K G.H}
    {P : coneM red →+ coneM red} {Q : involutionM red →+ involutionM red}
    (hc : ∀ a, D (cupMap red a) = cupMap red (C a))
    (hp : ∀ a, P (coneV red a) = coneV red (C a))
    (hq : ∀ a, Q (involutionV red a) = involutionV red (C a))
    (cp : OnCharts d (coneActionM red) P) (cq : OnCharts d (involutionActionM red) Q)
    (b : Base.Splits d (coneActionM red) P) (c : Base.Splits d (involutionActionM red) Q)
    (x : Null G) (h : Paired red d D x) : RealizedPair red d D b c x := by
  obtain ⟨V,W,e,hm,he,hv,hw,hev,cv,cw,l,i⟩ := h
  have sq := restriction_square red x he
  obtain ⟨f,hf⟩ := restriction_eq (cup_bijective red).2 (lieU_surj red x)
    (restriction_lie red x) hc hp hv
  obtain ⟨g,hg⟩ := restriction_eq (cup_bijective red).2 (groupU_surj red x)
    (restriction_group red x) hc hq hw
  have hu (z : coneM red) : Q (ambientChange red z) = ambientChange red (P z) := by
    obtain ⟨a,rfl⟩ := (coneV red).surjective z
    rw [hp,change_apply,change_apply,hq]
  let := cp.all.choose
  let := cq.all.choose
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,_,rl,_,rg,_⟩ := paired_rows red d x
  have bl := base_at_mark red rl cv
  have bi := base_at_mark red rg cw
  exact ⟨V,W,e,hv,hw,hev,he,f,g,hf,hg,sq,cv,cw,hm,bl,bi,l,i,
    attach f hf b bl l,attach g hg c bi i,link hm sq hu hev b c l i⟩

#print axioms restriction_square
#print axioms base_at_mark
#print axioms realize_pair

end
end FrobBridge
