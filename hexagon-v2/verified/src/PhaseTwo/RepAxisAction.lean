import PhaseTwo.RepAxis
import CharTwo.RankOrbitMinor

/-!
# Root differentials on the height filtration

Calculate the derivative of a slot at the identity by extending the
corresponding linear functional off the height space. Equivariance
expresses its matrix coefficient as the section along the root axis.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (u : Upper d J X) (e : Rows d J X)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem derivative_weight {a b : F.P} {v : G.lie} {x : B}
    (hv : F.T.Weight a v) (hx : x ∈ d.weight X.rep b) :
    X.rep.action v.val x ∈ d.weight X.rep (b + a) := by
  apply (d.eig_iff _).mpr
  intro t
  have ht := (d.eig_iff X.rep).mp hx t
  rw [X.act_rep] at ht
  rw [X.act_rep,X.translate_derivative,hv,ht,Submodule.coe_smul_of_tower,
    map_smul,map_smul,LinearMap.smul_apply,smul_smul,character_add,Units.val_mul]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem derivative_level (sep : G.separating) (v : G.lie)
    {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) :
    X.rep.action v.val x ∈ d.W X.rep m :=
  Representation.stable_of_points sep X.rep _ ((d.split X.rep).level_stable m) hx v.val

def raiseAt (sep : G.separating) (v : G.lie) (m : ℤ) :
    Module.End K (d.W X.rep m) :=
  (X.rep.action v.val).restrict (fun _ h => derivative_level sep v h)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem raiseAt_val (sep : G.separating) (v : G.lie) {m : ℤ} (x : d.W X.rep m) :
    (raiseAt sep v m x).val = X.rep.action v.val x.val := rfl

def slotOne (m : ℤ) (i : face d J) : d.W X.rep m →ₗ[K] K :=
  (LinearMap.proj (1 : G.Point K)).comp ((d.nabla i.val).subtype.comp (e.slot m i))

omit [Algebra.FiniteType K A] in
theorem axis_derivative (sep : G.separating) {a : F.P} (p : F.Parameter a)
    {m : ℤ} {i : face d J} (x : d.W X.rep m)
    (hx : ∀ t, (e.slot m i x).val (p.u t) = t) :
    slotOne e m i (raiseAt sep p.vector m x) = 1 := by
  let W := d.W X.rep m
  obtain ⟨q,hq⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  let l := (slotOne e m i).comp q
  have hl (y : d.W X.rep m) : l y.val = slotOne e m i y :=
    congrArg (slotOne e m i) (LinearMap.congr_fun hq y)
  have he : p.path.eval (X.rep.coeff l x.val) = Polynomial.X := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval,p.path_at,← G.regular_apply,
      Representation.regular_coeff,X.act_rep,Polynomial.eval_X]
    rw [hl ⟨_,d.W_act X x.property (p.u t)⟩]
    change (e.slot m i ⟨_,d.W_act X x.property (p.u t)⟩).val 1 = _
    rw [slot_action,inducedAct_apply,p.involution,mul_one,hx]
  rw [← hl,raiseAt_val,← Representation.coeff_eval,p.vector_apply,he,Polynomial.coeff_X_one]


end PhaseTwo.Rep
