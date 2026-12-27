import CharTwo.SymbolBiOrderFamilyGood
import CharTwo.SymbolBiOrderMonomials
import CharTwo.VertexGoodFiltration

/-!
# Good filtrations of multiplicity-free summands

For a stable subspace, a nonzero component in a height quotient forces the
corresponding highest line to lie in that subspace. A retraction splits the
space into two such subspaces with disjoint sets of highest lines. Thus the
target of the retraction has whole induced sections at exactly its labels.
The construction gives actual quotient maps and includes every height stage.
-/

namespace PhaseTwo.DefectGood
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {F : G.Flag} {d : F.Data}

/-- A linear splitting compatible with the action on geometric points. -/
structure Retract (X : G.AlgebraAction B) (Y : G.AlgebraAction C) where
  incl : C →ₗ[K] B
  proj : B →ₗ[K] C
  left_inv : Function.LeftInverse proj incl
  incl_act : ∀ g x, incl (Y.rep.onPoints g x) = X.rep.onPoints g (incl x)
  proj_act : ∀ g x, proj (X.rep.onPoints g x) = Y.rep.onPoints g (proj x)

variable [Infinite K]

theorem monomial_mem (u : d.UpperIso X) {P : Submodule K B} {i : d.Λ} {x : B}
    (hx : x ∈ P) (hn : x ≠ 0) (hh : d.weights.Highest X.rep.onPoints i.val x) :
    (u.monomial i 1).val ∈ P := by
  let z : X.upperFixed F := ⟨x,fun g hg => (X.act_rep g x).symm.trans (hh.2 g hg)⟩
  let c := (u.equiv z).coeff i
  have he : x = c • (u.monomial i 1).val :=
    ((d.split X.rep).proj_same hh.1).symm.trans
      ((u.projected z i).trans (congrArg Subtype.val (u.monomial_smul i c).symm))
  have hc : c ≠ 0 := fun h => hn (he.trans (by rw [h,zero_smul]))
  rw [he] at hx
  exact (P.smul_mem_iff hc).mp hx

theorem monomial_mem_of_component (p : d.SectionData) (e : d.HeightIso X)
    (u : d.UpperIso X) {P : Submodule K B} (hP : Symbol.Weights.Stable X.rep.onPoints P)
    {m : ℤ} {x : d.W X.rep m} {i : d.Λ} (hx : x.val ∈ P) (hn : e.readAt m i x ≠ 0) :
    (u.monomial i 1).val ∈ P := by
  obtain ⟨g,hg⟩ := e.readAt_detects hn
  have hp := (d.split X.rep).proj_mem (S := P) (fun t _ => hP t)
    ((X.act_rep g x.val) ▸ hP g x.val hx) i.val
  have hh := (d.split X.rep).proj_highest ((p.parameters.contracts p.positive).rational X.rep).1
    (d.W_act X x.property g) (i := i.val) (e.readAt_height hn)
  exact monomial_mem u hp hg hh

namespace Retract
variable (r : Retract X Y)

omit [Infinite K] in
theorem stable_range : Symbol.Weights.Stable X.rep.onPoints r.incl.range := by
  rintro g _ ⟨x,rfl⟩
  exact ⟨_,r.incl_act g x⟩

omit [Infinite K] in
theorem stable_ker : Symbol.Weights.Stable X.rep.onPoints r.proj.ker := by
  intro g x hx
  rw [LinearMap.mem_ker,r.proj_act,LinearMap.mem_ker.mp hx,map_zero]

theorem incl_level {m : ℤ} {y : C} (hy : y ∈ d.W Y.rep m) : r.incl y ∈ d.W X.rep m :=
  (d.split Y.rep).level_map _ _ r.incl_act hy

theorem proj_level {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) : r.proj x ∈ d.W Y.rep m :=
  (d.split X.rep).level_map _ _ r.proj_act hx

theorem incl_level_iff {m : ℤ} {y : C} : r.incl y ∈ d.W X.rep m ↔ y ∈ d.W Y.rep m :=
  ⟨fun h => (r.left_inv y) ▸ r.proj_level h,r.incl_level⟩

open Classical in
def labels (r : Retract X Y) (h : d.Expansion) (u : d.UpperIso X) (m : ℤ) :=
  (h.row m).filter fun i => (u.monomial i 1).val ∈ r.incl.range

theorem mem_labels (h : d.Expansion) (u : d.UpperIso X) (m : ℤ) (i : d.Λ) :
    i ∈ r.labels h u m ↔ d.height i.val = m ∧ (u.monomial i 1).val ∈ r.incl.range := by
  classical
  rw [labels,Finset.mem_filter,h.mem_row]

def liftLevel (r : Retract X Y) (d : F.Data) (m : ℤ) : d.W Y.rep m →ₗ[K] d.W X.rep m :=
  (r.incl.comp (d.W Y.rep m).subtype).codRestrict _ fun y => r.incl_level y.property

def row (r : Retract X Y) (e : d.HeightIso X) (m : ℤ) : d.W Y.rep m →ₗ[K] d.SectionSum :=
  (e.sectionsAt m).comp (((d.heightFiltration X).stepClass m).comp (r.liftLevel d m))

theorem row_mem (p : d.SectionData) (e : d.HeightIso X) (u : d.UpperIso X)
    (h : d.Expansion) (m : ℤ) (y : d.W Y.rep m) :
    r.row e m y ∈ d.sectionSupport (r.labels h u m) := by
  rw [d.mem_sectionSupport]
  intro i hi
  change e.readAt m i (r.liftLevel d m y) = 0
  by_contra hn
  exact hi ((r.mem_labels h u m i).mpr ⟨e.readAt_height hn,
    monomial_mem_of_component p e u r.stable_range ⟨y.val,rfl⟩ hn⟩)

theorem proj_read (p : d.SectionData) (e : d.HeightIso X) (u : d.UpperIso X)
    {m : ℤ} {i : d.Λ} (hi : (u.monomial i 1).val ∈ r.incl.range)
    (x : d.W X.rep m) :
    e.readAt m i (r.liftLevel d m ⟨r.proj x.val,r.proj_level x.property⟩) =
      e.readAt m i x := by
  let y : d.W Y.rep m := ⟨r.proj x.val,r.proj_level x.property⟩
  have hk : (r.liftLevel d m y - x).val ∈ r.proj.ker := by
    change r.proj (r.incl (r.proj x.val) - x.val) = 0
    rw [map_sub,r.left_inv _,sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub]
  by_contra hn
  have hz := monomial_mem_of_component p e u r.stable_ker hk hn
  obtain ⟨z,hz'⟩ := hi
  rw [LinearMap.mem_ker,← hz',r.left_inv z] at hz
  exact (u.monomial_ne i one_ne_zero) (hz'.symm.trans (by rw [hz,map_zero]))

theorem row_range (p : d.SectionData) (e : d.HeightIso X) (u : d.UpperIso X)
    (h : d.Expansion) (m : ℤ) :
    LinearMap.range (r.row e m) = d.sectionSupport (r.labels h u m) := by
  classical
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    exact r.row_mem p e u h m y
  intro z hz
  have hz' : z ∈ LinearMap.range (e.sectionsAt m) := by
    rw [e.sectionsAt_range,← d.sectionSupport_row h,d.mem_sectionSupport]
    intro i hi
    exact (d.mem_sectionSupport _ _).mp hz i (fun he => hi (Finset.mem_filter.mp he).1)
  obtain ⟨q,rfl⟩ := hz'
  obtain ⟨x,rfl⟩ := (d.heightFiltration X).stepClass_surjective m q
  let y : d.W Y.rep m := ⟨r.proj x.val,r.proj_level x.property⟩
  refine ⟨y,?_⟩
  apply DirectSum.ext
  intro i
  by_cases hi : i ∈ r.labels h u m
  · exact r.proj_read p e u ((r.mem_labels h u m i).mp hi).2 x
  exact ((d.mem_sectionSupport _ _).mp (r.row_mem p e u h m y) i hi).trans
    ((d.mem_sectionSupport _ _).mp hz i hi).symm

def block (r : Retract X Y) (p : d.SectionData) (e : d.HeightIso X)
    (u : d.UpperIso X) (h : d.Expansion) (m : ℤ) :
    d.SectionBlock Y.rep (d.W Y.rep (m-1)) (d.W Y.rep m) (r.labels h u m) where
  le := d.W_mono _ (by omega)
  stable := (d.split Y.rep).level_stable m
  row := r.row e m
  range := r.row_range p e u h m
  kernel y := by
    change e.sectionsAt m ((d.heightFiltration X).stepClass m (r.liftLevel d m y)) = 0 ↔ _
    rw [map_eq_zero_iff _ (e.sectionsAt_injective m)]
    exact ((d.heightFiltration X).stepClass_zero_iff (r.liftLevel d m y)).trans r.incl_level_iff
  action g y i := by
    refine Eq.trans ?_ (e.readAt_action m i (r.liftLevel d m y) g)
    apply congrArg (e.readAt m i)
    exact Subtype.ext ((r.incl_act g y.val).trans (X.act_rep _ _))

include r in
theorem good (p : d.SectionData) (e : d.HeightIso X) (u : d.UpperIso X) (h : d.Expansion) :
    Nonempty (d.GoodFiltration Y) := by
  let U (n : ℕ) := d.W Y.rep ((n : ℤ)-1)
  have hz : U 0 = ⊥ := by
    apply le_bot_iff.mp
    intro y hy
    have hh := r.incl_level (d := d) (m := (↑(0 : ℕ) : ℤ)-1) hy
    rw [e.W_negative (by omega),Submodule.mem_bot] at hh
    exact (Submodule.mem_bot K).mpr (r.left_inv.injective (hh.trans (map_zero _).symm))
  have hex (y : C) : ∃ n, y ∈ U n := by
    obtain ⟨m,hm⟩ := d.W_exhaustive Y.rep y
    exact ⟨m.toNat+1,d.W_mono _ (by omega : m ≤ (↑(m.toNat+1 : ℕ) : ℤ)-1) hm⟩
  obtain ⟨J,_⟩ := SectionSeries.of_blocks (d := d) (V := Y.rep) (P := fun _ => True)
      U hz hex (fun n => by
        unfold U
        rw [show (↑(n+1 : ℕ) : ℤ)-1 = n by omega]
        exact ⟨_,fun _ _ => trivial,⟨r.block p e u h n⟩⟩)
  exact ⟨J.asGood⟩

end Retract
end
end PhaseTwo.DefectGood
