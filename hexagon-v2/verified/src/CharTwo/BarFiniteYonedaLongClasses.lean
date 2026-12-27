import CharTwo.BarFiniteYonedaFlatten
import CharTwo.BarFiniteYonedaRealization

/-!
# Classes under diagrams of unsegmented long sequences

The quotient using diagrams on the displayed terms agrees with the
one remembering the kernel objects. The comparison to finite terms
also holds with this presentation. The common finite target is an
actual long sequence.
-/

namespace CharTwo.Bar.Yoneda
noncomputable section
set_option autoImplicit false

variable {A : Type} [Ring A]
    {X X' Y Y' M M' N N' W W' Z : Obj A} {n p q : ℕ}


theorem diagramMap {U W : Type 1} {r : U → U → Prop} {s : W → W → Prop} (f : U → W)
    (hf : ∀ x y, r x y → s (f x) (f y)) {x y : U} (h : Relation.EqvGen r x y) :
    Relation.EqvGen s (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  | rel x y h => exact .rel _ _ (hf x y h)

theorem Seq.Same.flatten {e d : Seq X Y n} (h : e.Same d) :
    e.flatten.Same d.flatten :=
  diagramMap Seq.flatten (fun e d => (e.flatten_step d).mpr) h

theorem Long.cut_same (e d : Long X Y n) : e.cut.Same d.cut ↔ e.Same d := by
  constructor
  · intro h
    have k := Seq.Same.flatten h
    rwa [e.flatten_cut,d.flatten_cut] at k
  exact diagramMap Long.cut (fun e d => (e.cut_step d).mpr)

theorem Seq.cut_flatten (e : Seq X Y n) : e.Step e.flatten.cut := by
  rw [← e.flatten_step,e.flatten.flatten_cut]
  exact (e.flatten_step e).mpr e.maps_id

theorem Seq.flatten_same (e d : Seq X Y n) :
    e.flatten.Same d.flatten ↔ e.Same d := by
  refine ⟨fun h => ?_,Same.flatten⟩
  exact Relation.EqvGen.trans _ _ _ (.rel _ _ e.cut_flatten)
    (.trans _ _ _ ((Long.cut_same _ _).mpr h) (.symm _ _ (.rel _ _ d.cut_flatten)))

namespace Long

def toLong : Seq.Classes X Y n → Classes X Y n :=
  Quotient.lift (fun e => e.flatten.project) (fun _ _ h => project_eq.mpr (Seq.Same.flatten h))

theorem toLong_bijective : Function.Bijective (toLong (X := X) (Y := Y) (n := n)) := by
  constructor
  · intro x y h
    obtain ⟨e,rfl⟩ := Quotient.exists_rep x
    obtain ⟨d,rfl⟩ := Quotient.exists_rep y
    exact Seq.cls_eq.mpr ((e.flatten_same d).mp (project_eq.mp h))
  intro x
  obtain ⟨e,rfl⟩ := Quotient.exists_rep x
  exact ⟨e.cut.cls,congrArg project e.flatten_cut⟩

def equivalence (X Y : Obj A) (n : ℕ) : Seq.Classes X Y n ≃ Classes X Y n :=
  Equiv.ofBijective _ toLong_bijective

theorem equivalence_apply (e : Seq X Y n) :
    equivalence X Y n e.cls = e.flatten.project := rfl

end Long

@[ext] structure FiniteLong (X Y : Obj A) (n : ℕ) where
  val : Long X Y n
  terms : val.FiniteTerms

namespace FiniteLong

def Step (e d : FiniteLong X Y n) : Prop := e.val.Step d.val

def Same (e d : FiniteLong X Y n) : Prop := Relation.EqvGen Step e d

instance setoid (X Y : Obj A) (n : ℕ) : Setoid (FiniteLong X Y n) := Relation.EqvGen.setoid Step

abbrev Classes (X Y : Obj A) (n : ℕ) := Quotient (setoid X Y n)

def project (e : FiniteLong X Y n) : Classes X Y n := Quotient.mk _ e

theorem project_eq {e d : FiniteLong X Y n} : e.project = d.project ↔ e.Same d :=
  ⟨Quotient.exact,fun h => Quotient.sound (a := e) (b := d) h⟩

theorem Same.forget {e d : FiniteLong X Y n} (h : e.Same d) : e.val.Same d.val :=
  diagramMap val (fun _ _ k => k) h

def forget : Classes X Y n → Long.Classes X Y n :=
  Quotient.lift (fun e => e.val.project) (fun _ _ h => Long.project_eq.mpr (Same.forget h))

def splice (e : FiniteLong X Y p) (d : FiniteLong Y Z q) : FiniteLong X Z (q+p+1) :=
  ⟨e.val.splice d.val,(e.val.finite_splice d.val).mpr ⟨e.terms,d.terms⟩⟩

end FiniteLong

variable {K : Type} [Field K] [CharP K 2] [Algebra K A] [Module.Finite K A]
  {ε : A →ₐ[K] K} {u : ToI ε X} (hx : Identifies ε p u) (hy : Y.Finite)

include hx hy in
theorem Long.finite_target (e : Long X Y n) :
    ∃ r : FiniteLong X Y n, ∀ d, e.Same d → d.Step r.val := by
  obtain ⟨r,hr,hu⟩ := e.cut.finite_target hx hy
  refine ⟨⟨r.flatten,r.flatten_terms.mpr hr⟩,fun d h => ?_⟩
  have k := (d.cut.flatten_step r).mpr (hu d.cut ((e.cut_same d).mpr h))
  rwa [d.flatten_cut] at k

namespace FiniteLong

include hx hy

theorem common_iff (e d : FiniteLong X Y n) :
    e.val.Same d.val ↔ ∃ r : FiniteLong X Y n, e.Step r ∧ d.Step r := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := e.val.finite_target hx hy
    exact ⟨r,hr _ (.refl _),hr _ h⟩
  rintro ⟨r,he,hd⟩
  exact Relation.EqvGen.trans _ _ _ (.rel _ _ he) (.symm _ _ (.rel _ _ hd))

theorem same_iff (e d : FiniteLong X Y n) : e.Same d ↔ e.val.Same d.val := by
  refine ⟨Same.forget,fun h => ?_⟩
  obtain ⟨r,he,hd⟩ := (e.common_iff hx hy d).mp h
  exact Relation.EqvGen.trans _ _ _ (.rel _ _ he) (.symm _ _ (.rel _ _ hd))

theorem forget_bijective : Function.Bijective (forget (X := X) (Y := Y) (n := n)) := by
  constructor
  · intro x y h
    obtain ⟨e,rfl⟩ := Quotient.exists_rep x
    obtain ⟨d,rfl⟩ := Quotient.exists_rep y
    exact project_eq.mpr ((e.same_iff hx hy d).mpr (Long.project_eq.mp h))
  intro x
  obtain ⟨e,rfl⟩ := Quotient.exists_rep x
  obtain ⟨r,hr⟩ := e.finite_target hx hy
  exact ⟨r.project,Long.project_eq.mpr (.symm _ _ (.rel _ _ (hr _ (.refl _))))⟩

def equivalence (hX : Identifies ε p u) (hY : Y.Finite) (n : ℕ) :
    Classes X Y n ≃ Long.Classes X Y n :=
  Equiv.ofBijective _ (forget_bijective hX hY)

end FiniteLong

end
end CharTwo.Bar.Yoneda
