import TargetBridgeImage
import Char2AtlasSheafEquiv

/-! Compute the common-field stalks from prime localization. Transfer
basic-open localization to the old restriction maps via the sheaf isomorphism.
The proof applies to empty basic opens as well. -/
namespace TargetBridge
open TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

variable {K Y : Type} [Field K] [TopologicalSpace Y] {P : LRS K Y}
    (g : Generic P) {U : Opens Y} {T : Subalgebra K g.E}
    (c : Chart P T U)
    (val : ∀ (h : (U : Set Y).Nonempty) (a : T), g.sheaf.gen h (c.coord a) = (a : g.E))

include val in
theorem point_values (x : U) (a : T) : g.toField x.val (c.eval x a) = a :=
  (g.germ_value x.property _).trans (val _ a)

variable [IsFractionRing T g.E]

include val in
theorem point_rings (x : U) : g.sheaf.stalks x.val = Base.rings K T g.E (c.spec x) := by
  rw [← g.range]
  ext z
  rw [Base.mem_iff]
  have e (r : T) : g.toField x.val (c.eval x r) = algebraMap T g.E r :=
    point_values g c val x r
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨a, b, hb, h⟩ := c.present x s
    refine ⟨b, a, hb, ?_⟩
    change g.toField x.val s * algebraMap T g.E b = algebraMap T g.E a
    rw [← e, ← e, ← map_mul, h]
  · rintro ⟨b, a, hb, he⟩
    have h := (c.unit x b).mpr hb
    obtain ⟨v, hv⟩ := h.exists_left_inv
    refine ⟨c.eval x a * v, ?_⟩
    change g.toField x.val (c.eval x a * v) = z
    apply (h.map (g.toField x.val)).mul_right_cancel
    rw [← map_mul, mul_assoc, hv, mul_one, e, e, he]

variable [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (h : LocallyFT P)

theorem Generic.natural {V : Opens Y} (i : V ≤ U) (s : P.obj U) :
    g.sections h V (P.res i s) = restrict i (g.sections h U s) := g.sheaf.natural i s

theorem Generic.germ_commutes {y : Y} (m : y ∈ U) (s : P.obj U) :
    g.stalkIso h y (P.germ m s) = germ g.sheaf.stalks ⟨y,m⟩ (g.sections h U s) :=
  Subtype.ext (g.germ_value m s)

def asPatch : g.sheaf.Patch T U where
  pt := c.spec
  emb := c.spec.isOpenEmbedding
  coord := c.coord
  value := val
  principal b hb := by
    let o : Identification g.sheaf.stalks (Base.rings K T g.E) U :=
      ⟨c.spec, c.spec.isOpenEmbedding, point_rings g c val⟩
    let i := overBasic_le o.emb b
    let V := overBasic o.emb b
    let := ((P.res i).comp c.coord).toRingHom.toAlgebra
    let := (baseOn o.regular i).toRingHom.toAlgebra
    let : IsLocalization.Away b (Sec g.sheaf.stalks V) := o.orbitOpen.principal b hb
    have comm (r : T) : g.sections h V (P.res i (c.coord r)) = baseOn o.regular i r := by
      apply sec_ext
      intro x
      exact (g.sheaf.compat i ⟨x.val, x.property⟩ (c.coord r)).trans (val _ r)
    let e : P.obj V ≃ₐ[T] Sec g.sheaf.stalks V :=
      AlgEquiv.ofRingEquiv (f := (g.sections h V).toRingEquiv) comm
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers b) e.symm

#print axioms point_rings
#print axioms Generic.natural
#print axioms Generic.germ_commutes
#print axioms asPatch

end
end TargetBridge
