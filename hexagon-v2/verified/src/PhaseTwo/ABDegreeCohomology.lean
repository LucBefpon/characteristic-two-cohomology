import PhaseTwo.ABDegreeCompatible

/-! # Untwisted homogeneous cohomology and its natural projectors -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.Extension.ConstantRees
open CharTwo.Extension.TangentAndRees
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B}


/-- The actual degree-q summand with the inverse scalar twist of B. -/
abbrev piece (G : AffineGroup K B) (q : ℕ) : Submodule K (Untwist K G.FirstExt) :=
  Untwist.sub (G.FirstExtq q)

def projector (G : AffineGroup K B) (q : ℕ) :
    Untwist K G.FirstExt →ₗ[K] Untwist K G.FirstExt where
  toFun x := Untwist.of K _ ((firstExtNatGrading G).proj q x.val)
  map_add' x y := congrArg (Untwist.of K _) (map_add _ x.val y.val)
  map_smul' c x := by
    rw [Untwist.val_smul,map_smul,RingHom.id_apply,Untwist.smul_of]

theorem projector_mem (G : AffineGroup K B) (q : ℕ) (x : Untwist K G.FirstExt) :
    projector G q x ∈ piece G q := extInternal_proj_mem_FirstExtq q x.val

theorem projector_fixes (G : AffineGroup K B) (q : ℕ)
    (x : Untwist K G.FirstExt) (hx : x ∈ piece G q) : projector G q x = x :=
  congrArg (Untwist.of K _) (proj_of_degree ((Untwist.mem_sub).mp hx))

/-- The actual derived restriction with both source and target homogeneous. -/
def restriction (ι : L.Hom G) (q : ℕ) : piece G q →ₗ[K] piece L q :=
  ((Untwist.extend ι.pullExt).toLinearMap.domRestrict _).codRestrict _
    fun x => Untwist.mem_sub.mpr (ι.pullExt_degree (Untwist.mem_sub.mp x.property))

theorem restriction_apply (ι : L.Hom G) (q : ℕ) (x : piece G q) :
    (restriction ι q x).val.val = ι.pullExt x.val.val := rfl

theorem pull_projector (ι : L.Hom G) (q : ℕ) (x : Untwist K G.FirstExt) :
    Untwist.extend ι.pullExt (projector G q x) =
      projector L q (Untwist.extend ι.pullExt x) := by
  apply congrArg (Untwist.of K _)
  change ι.pullExt ((firstExtNatGrading G).proj q x.val) =
    (firstExtNatGrading L).proj q (ι.pullExt x.val)
  obtain ⟨S,hs⟩ := (firstExtNatGrading G).decompose x.val
  rw [← hs,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (firstExtNatGrading G).proj j x.val ∈ G.FirstExtq j :=
    extInternal_proj_mem_FirstExtq j x.val
  have ha := proj_of_degree (ι.pullExt_degree hj)
  conv_rhs => rw [← ha]
  rw [NatGrading.proj_idem,NatGrading.proj_idem,ha]
  split <;> simp

variable [IsAlgClosed K]

theorem projector_act (red : G.Reductive) (q : ℕ)
    (g : G.Point K) (x : Untwist K G.FirstExt) :
    projector G q ((G.extUntwist red.smooth).act g x) =
      (G.extUntwist red.smooth).act g (projector G q x) := by
  unfold AffineGroup.extUntwist
  rw [AlgebraAction.untwist_act,AlgebraAction.untwist_act]
  apply congrArg (Untwist.of K _)
  rw [AlgebraAction.act_apply,AlgebraAction.act_apply]
  exact proj_action red.smooth q (G.pointDual g) x.val

theorem retract_ext (red : G.Reductive) (q : ℕ) :
    Retracts (G.extUntwist red.smooth).rep (projector G q) (piece G q) ⊤ := by
  refine ⟨le_top,fun x _ => projector_mem G q x,projector_fixes G q,
    fun x => projector_fixes G q _ (projector_mem G q x),fun g x => ?_⟩
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep,projector_act red]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsAlgClosed K] in
theorem retract_along {C : Type} [CommRing C] [Algebra K C] {X : G.AlgebraAction C}
    {e : C →ₗ[K] C} {S : Submodule K C} (r : Retracts X.rep e S ⊤) (ι : L.Hom G) :
    Retracts (X.alongHom ι).rep e S ⊤ := by
  refine ⟨r.le,r.mem,r.fixes,r.idem,fun g x => ?_⟩
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep,Refine.along_act,
    ← AlgebraAction.act_rep,← AlgebraAction.act_rep,r.act]


end
end PhaseTwo.ABDegree
