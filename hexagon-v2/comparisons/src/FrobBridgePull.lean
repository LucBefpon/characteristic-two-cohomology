import FrobBridgeClosedMap

/-! Functoriality of the existing atlas quotient on locally liftable
sections. This applies to cuts by the immersion as well as inclusions
between two simultaneous closed sets. -/
namespace FrobBridge.Closed
open CategoryTheory TopologicalSpace Char2Atlas Char2Atlas.Reduced
noncomputable section
set_option autoImplicit false

variable {K E Q Y X : Type} [Field K] [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [TopologicalSpace Y] [TopologicalSpace X]
    {L : Y → Subalgebra K E} {M : X → Subalgebra K Q}
    [∀ y, IsLocalRing (L y)] [∀ x, IsLocalRing (M x)]
    {Z : Set Y} {W : Set X} {U V : Opens Y}
    (r : Representatives L) (f : RingedMap L M) (h : Set.MapsTo f.pt W Z)

include h in
theorem pull_vanishing (s : Sec L U) (hs : s ∈ vanishing L Z U) :
    f.app U s ∈ vanishing M W (preimage f.cont U) := by
  apply mem_vanishing.mpr
  intro x hx
  have hn := mem_vanishing.mp hs ⟨f.pt x.val,x.property⟩ (h hx)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hn ⊢
  exact fun hu => hn (f.localOnGerms U x.val x.property s hu)

/-- Induced map of quotient stalks, built from the given locally ringed map. -/
def fibrePull (x : X) : Fibre L Z (f.pt x) →+* Fibre M W x :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (germIdeal M W x)).comp
    (f.stalk r x).choose.toRingHom) (by
      intro a ha
      obtain ⟨U,hx,s,hs,rfl⟩ := (mem_germIdeal r).mp ha
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.subset_span
      exact ⟨preimage f.cont U,hx,f.app U s,pull_vanishing f h s hs,
        ((f.stalk r x).choose_spec.2 U hx s).symm⟩)

theorem fibrePull_germ (x : X) (hx : f.pt x ∈ U) (s : Sec L U) :
    fibrePull r f h x (atPoint L Z hx s) = atPoint M W (y := x) (U := preimage f.cont U)
      hx (f.app U s) :=
  congrArg (Ideal.Quotient.mk (germIdeal M W x)) ((f.stalk r x).choose_spec.2 U hx s)

theorem fibrePull_local (x : W) : IsLocalHom (fibrePull r f h x.val) := by
  let := fibre_nontrivial M x
  let := IsLocalHom.of_surjective (Ideal.Quotient.mk (germIdeal M W x.val))
    Ideal.Quotient.mk_surjective
  let := (f.stalk r x.val).choose_spec.1
  constructor
  intro a ha
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  change IsUnit (Ideal.Quotient.mk (germIdeal M W x.val) ((f.stalk r x.val).choose b)) at ha
  exact (IsLocalHom.map_nonunit _ (IsLocalHom.map_nonunit _ ha)).map (Ideal.Quotient.mk _)

def pull (U : Opens Y) : Sections L Z U →+* Sections M W (preimage f.cont U) where
  toFun s := ⟨fun x => fibrePull r f h x.val (s.val ⟨f.pt x.val,x.property⟩),by
    intro x hx
    obtain ⟨V,hv,i,t,ht⟩ := s.property (f.pt x) hx
    refine ⟨preimage f.cont V,hv,preimage_le f.cont i,f.app V t,fun y hy => ?_⟩
    exact (congrArg (fibrePull r f h y) (ht (f.pt y) hy)).trans (fibrePull_germ r f h y hy t)⟩
  map_zero' := Reduced.ext fun x => (fibrePull r f h x.val).map_zero'
  map_one' := Reduced.ext fun x => (fibrePull r f h x.val).map_one'
  map_add' _ _ := Reduced.ext fun x => (fibrePull r f h x.val).map_add' _ _
  map_mul' _ _ := Reduced.ext fun x => (fibrePull r f h x.val).map_mul' _ _

theorem pull_reduce (s : Sec L U) :
    pull r f h U (reduce L Z U s) = reduce M W _ (f.app U s) :=
  Reduced.ext fun x => fibrePull_germ r f h x.val x.property s

theorem pull_natural (i : V ≤ U) (s : Sections L Z U) :
    res M W (preimage_le f.cont i) (pull r f h U s) = pull r f h V (res L Z i s) := rfl

#print axioms pull_vanishing
#print axioms fibrePull_germ
#print axioms fibrePull_local
#print axioms pull_reduce
#print axioms pull_natural

end
end FrobBridge.Closed
