import CharTwo.CascadeOrder
import CharTwo.CascadePath

/-! # Products of the commuting rank-one subgroups along the cascade -/
namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace OrderedProduct
variable {G ι : Type} [Group G] {a : G} {l : List ι} {f g : ι → G}

theorem commute (h : ∀ i ∈ l, Commute a (f i)) : Commute a (l.map f).prod := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    exact (h i (List.mem_cons_self ..)).mul_right (ih (fun j hj => h _ (List.mem_cons_of_mem _ hj)))

theorem mul (nd : l.Nodup) (h : ∀ i j, i ≠ j → Commute (g i) (f j)) :
    (l.map fun i => f i * g i).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    have he := commute (a := g i) (l := l) (f := f)
      (fun j hj => h i j (fun e => hi (e.symm ▸ hj)))
    simp only [List.map_cons,List.prod_cons,ih hl,mul_assoc]
    rw [he.left_comm]

theorem inverse (nd : l.Nodup) (h : ∀ i j, i ≠ j → Commute (f i) (f j))
    (inv : ∀ i, (f i)⁻¹ = f i) : (l.map f).prod⁻¹ = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    have he := commute (a := f i) (l := l) (f := f)
      (fun j hj => h i j (fun e => hi (e.symm ▸ hj)))
    rw [List.map_cons,List.prod_cons,mul_inv_rev,ih hl,inv,he.eq]

theorem conjugate (u : G) (h : ∀ i ∈ l, u⁻¹ * f i * u = g i) :
    u⁻¹ * (l.map f).prod * u = (l.map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,
      ← h i (List.mem_cons_self ..),← ih (fun j hj => h _ (List.mem_cons_of_mem _ hj))]
    simp only [mul_assoc,mul_inv_cancel_left]

end OrderedProduct

namespace AffineGroup.Flag.Data.RootGroups
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (p : d.RootGroups)

/-- Only the point-level commutators between distinct rank-one
subgroups are needed for the polynomial family. -/
structure Strong : Prop where
  pp : ∀ i j : d.cascade, i ≠ j → ∀ x y,
    Commute ((p.member i).plus.u x) ((p.member j).plus.u y)
  mm : ∀ i j : d.cascade, i ≠ j → ∀ x y,
    Commute ((p.member i).minus.u x) ((p.member j).minus.u y)
  pm : ∀ i j : d.cascade, i ≠ j → ∀ x y,
    Commute ((p.member i).plus.u x) ((p.member j).minus.u y)

def upperProduct (x : K) : G.Point K := (d.order.map fun i => (p.member i).plus.u x).prod

def lowerProduct (x : K) : G.Point K := (d.order.map fun i => (p.member i).minus.u x).prod

theorem lower_zero : p.lowerProduct 0 = 1 := by
  simp [lowerProduct,Parameter.zero]

theorem lower_add (h : p.Strong) (x y : K) :
    p.lowerProduct (x+y) = p.lowerProduct x * p.lowerProduct y := by
  simp only [lowerProduct,Parameter.add]
  exact OrderedProduct.mul (d.ordered_nodup d.ordered) (fun i j hij => h.mm i j hij y x)

variable [CharP K 2]

namespace Strong
variable {p} (h : p.Strong)
include h

theorem np (i j : d.cascade) (hij : i ≠ j) (x : K) :
    Commute (p.member i).n ((p.member j).plus.u x) := by
  rw [(p.member i).representative]
  exact ((h.pp _ _ hij _ _).mul_left (h.pm _ _ hij.symm _ _).symm).mul_left (h.pp _ _ hij _ _)

theorem nm (i j : d.cascade) (hij : i ≠ j) (x : K) :
    Commute (p.member i).n ((p.member j).minus.u x) := by
  rw [(p.member i).representative]
  exact ((h.pm _ _ hij _ _).mul_left (h.mm _ _ hij _ _)).mul_left (h.pm _ _ hij _ _)

theorem nn (i j : d.cascade) (hij : i ≠ j) :
    Commute (p.member i).n (p.member j).n := by
  rw [(p.member j).representative]
  exact ((h.np _ _ hij _).mul_right (h.nm _ _ hij _)).mul_right (h.np _ _ hij _)

theorem n_inv : p.n⁻¹ = p.n :=
  OrderedProduct.inverse (d.ordered_nodup d.ordered) h.nn (fun i => (p.member i).inv)

theorem upper_inv (x : K) : (p.upperProduct x)⁻¹ = p.upperProduct x :=
  OrderedProduct.inverse (d.ordered_nodup d.ordered)
    (fun _ _ hij => h.pp _ _ hij x x) (fun i => (p.member i).plus.involution x)

theorem lower_inv (x : K) : (p.lowerProduct x)⁻¹ = p.lowerProduct x := by
  apply inv_eq_of_mul_eq_one_right
  rw [← p.lower_add h,CharTwo.add_self_eq_zero,p.lower_zero]

theorem upper_mem (x : K) : p.upperProduct x ∈ F.U := by
  refine ⟨Subgroup.list_prod_mem _ (fun g hg => ?_),1,?_⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact ((p.member i).positive x).1
  · rw [pow_one,sq]
    simpa only [h.upper_inv x] using inv_mul_cancel (p.upperProduct x)

theorem gauss : p.lowerProduct 1 = p.upperProduct 1 * p.n * p.upperProduct 1 := by
  let u := fun i => (p.member i).plus.u 1
  let n := fun i => (p.member i).n
  have hd := d.ordered_nodup d.ordered
  have hp := OrderedProduct.mul (f := u) (g := n) hd (fun i j hij => h.np i j hij _)
  have hq := OrderedProduct.mul (f := fun i => u i * n i) (g := u) hd
    (fun i j hij => (h.pp _ _ hij _ _).mul_right (h.np _ _ hij.symm _).symm)
  rw [hp] at hq
  simp only [lowerProduct,Root.gauss_one]
  exact hq

end Strong

variable [Infinite K]

def path : G.Point (Polynomial K) := (d.order.map fun i => (p.member i).minus.path).prod

omit [CharP K 2] in
theorem path_at (x : K) : Point.specializeAt x p.path = p.lowerProduct x := by
  rw [path,map_list_prod,List.map_map]
  simp only [Function.comp_def,Parameter.path_at,lowerProduct]

def curve (h : p.Strong) : G.Arc K :=
  p.path.toArc (by rw [p.path_at,p.lower_zero]) (fun x => by rw [p.path_at,h.lower_inv])

theorem curve_at (h : p.Strong) (t : K) : (p.curve h).specialize t = p.lowerProduct t := p.path_at t

end AffineGroup.Flag.Data.RootGroups
end
end CharTwo
