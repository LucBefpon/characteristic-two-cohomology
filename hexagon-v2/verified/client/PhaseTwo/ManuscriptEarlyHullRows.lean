import PhaseTwo.ManuscriptEarlyHullTensor

/-! # The Grosshans inclusion with arbitrary multiplicity spaces, Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

abbrev Factor (d : F.Data) (V : G.Representation M) {m : ℤ} (i : Label d m) :=
  Tensor d i.val (Highest d V i.val)
abbrev Row (d : F.Data) (V : G.Representation M) (m : ℤ) :=
  ⨁ i : Label d m, Factor d V i
abbrev Prev (d : F.Data) (V : G.Representation M) (m : ℤ) :=
  (d.W V (m-1)).comap (d.W V m).subtype
abbrev Grade (d : F.Data) (V : G.Representation M) (m : ℤ) :=
  ↥(d.W V m) ⧸ Prev d V m

def read (i : Label d m) (g : G.Point K) : Row d V m →ₗ[K] M :=
  (eval d i.val (Highest d V i.val) g).comp (DirectSum.component K _ (Factor d V) i)

theorem read_apply (z : Row d V m) (i : Label d m) (g : G.Point K) :
    read i g z = eval d i.val (Highest d V i.val) g (z i) := rfl

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

include red in
theorem read_ext {y z : Row d V m} (h : ∀ i g, read i g y = read i g z) : y = z := by
  apply DirectSum.ext
  intro i
  let _ : Module.Finite K (d.nabla i.val) := (d.orderSectionData red).finite i.val
  exact eval_ext d i.val _ (h i)

include red in
theorem component_exists (i : Label d m) (x : d.W V m) :
    ∃ z : Factor d V i, ∀ g, eval d i.val _ g z = value d V i.val g x.val := by
  let _ : Module.Finite K (d.nabla i.val) := (d.orderSectionData red).finite i.val
  have hx : x.val ∈ d.W V (d.height i.val) := by rw [i.property]; exact x.property
  exact tensor_exists d i.val _ _ (value_highest hx) (section_mem red hx)

/-- The unique component is evaluated using the top projection on every translate. -/
def component (i : Label d m) : d.W V m →ₗ[K] Factor d V i where
  toFun x := (component_exists red i x).choose
  map_add' x y := by
    let _ : Module.Finite K (d.nabla i.val) := (d.orderSectionData red).finite i.val
    apply eval_ext d i.val
    intro g
    rw [(component_exists red i (x+y)).choose_spec g,map_add,
      (component_exists red i x).choose_spec g,(component_exists red i y).choose_spec g]
    exact map_add _ _ _
  map_smul' c x := by
    let _ : Module.Finite K (d.nabla i.val) := (d.orderSectionData red).finite i.val
    apply eval_ext d i.val
    intro g
    rw [(component_exists red i (c • x)).choose_spec g,map_smul,
      (component_exists red i x).choose_spec g]
    exact map_smul _ _ _

theorem component_eval (i : Label d m) (x : d.W V m) (g : G.Point K) :
    eval d i.val _ g (component red i x) = value d V i.val g x.val :=
  (component_exists red i x).choose_spec g

theorem finite_support (x : d.W V m) :
    {i : Label d m | component red i x ≠ 0}.Finite := by
  obtain ⟨s,hs⟩ := value_support d V x.val
  refine (s.finite_toSet.preimage (f := fun i : Label d m => i.val)
    Subtype.val_injective.injOn).subset ?_
  intro i hi
  by_contra hn
  apply hi
  let _ : Module.Finite K (d.nabla i.val) := (d.orderSectionData red).finite i.val
  apply eval_ext d i.val
  intro g
  rw [component_eval,hs i.val hn,map_zero]

def rows (d : F.Data) (V : G.Representation M) (m : ℤ) : d.W V m →ₗ[K] Row d V m where
  toFun x := ⟨fun i => component red i x, Trunc.mk
    ⟨(finite_support red x).toFinset.val, fun i => by
      by_cases h : component red i x = 0
      · exact Or.inr h
      exact Or.inl (Finset.mem_val.mpr ((Set.Finite.mem_toFinset _).mpr h))⟩⟩
  map_add' x y := DFinsupp.ext fun i => map_add (component red i) x y
  map_smul' c x := DFinsupp.ext fun i => map_smul (component red i) c x

theorem read_rows (i : Label d m) (x : d.W V m) (g : G.Point K) :
    read i g (rows red d V m x) = value d V i.val g x.val := component_eval red i x g

theorem rows_ker (d : F.Data) (V : G.Representation M) (m : ℤ) :
    (rows red d V m).ker = Prev d V m := by
  ext x
  change rows red d V m x = 0 ↔ x.val ∈ d.W V (m-1)
  rw [prev_iff x.property]
  constructor
  · intro h i g
    rw [← read_rows red i x, h, map_zero]
  intro h
  apply read_ext red
  intro i g
  rw [read_rows,h,map_zero]

private def induce {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommMonoid Y] [Module K Y] (p : X →ₗ[K] Y) (N : Submodule K X)
    (h : p.ker = N) : (X ⧸ N) →ₗ[K] Y :=
  let _ : AddCommGroup Y := Module.addCommMonoidToAddCommGroup K
  N.liftQ p h.ge

private theorem induce_injective {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommMonoid Y] [Module K Y] (p : X →ₗ[K] Y) (N : Submodule K X)
    (h : p.ker = N) : Function.Injective (induce p N h) := by
  let _ : AddCommGroup Y := Module.addCommMonoidToAddCommGroup K
  exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ p h.ge h.le)

def inclusion (d : F.Data) (V : G.Representation M) (m : ℤ) :
    Grade d V m →ₗ[K] Row d V m :=
  induce (rows red d V m) (Prev d V m) (rows_ker red d V m)

theorem inclusion_mk (x : d.W V m) :
    inclusion red d V m ((Prev d V m).mkQ x) = rows red d V m x := rfl

theorem lemma3_1_inclusion (d : F.Data) (V : G.Representation M) (m : ℤ) :
    Function.Injective (inclusion red d V m) :=
  induce_injective _ _ (rows_ker red d V m)

theorem rows_action (i : Label d m) (x : d.W V m) (g : G.Point K) :
    rows red d V m ⟨_,(d.split V).level_stable m g _ x.property⟩ i =
      TensorProduct.map (inducedAct d.weights i.val g) LinearMap.id (rows red d V m x i) := by
  let _ : Module.Finite K (d.nabla i.val) := (d.orderSectionData red).finite i.val
  apply eval_ext d i.val
  intro y
  rw [← read_apply,read_rows,eval_act,← read_apply,read_rows]
  exact value_act g y x.val

end
end PhaseTwo.Manuscript.Hull
