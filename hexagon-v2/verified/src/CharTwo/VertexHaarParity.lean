import CharTwo.VertexHaarIntegral

/-!
# The zero infinitesimal torus character projector

The projector retains the right-torus weights divisible by two in
the actual character lattice. It commutes with left translations and
with multiplication by squares.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open CharTwo.AffineGroup.Cartier CharTwo.Lattice Symbol
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
    {a b : F.P} {x y : A}

abbrev rightSplit := right_split d.regular_split

theorem right_eig_iff : x ∈ d.weights.eig G.regularR a ↔ Eigen F a x := by
  rw [d.weights.mem_eig]
  constructor
  · intro he t
    rw [he _ ⟨t,rfl⟩]
    exact congrArg (· • x) (F.T.χ_apply _ _)
  intro he t ht
  obtain ⟨u,rfl⟩ := ht
  change _ = F.T.χ a (F.T.τ u) • _
  rw [he,F.T.χ_apply]

theorem right_eig (a : F.P) (x : A) : Eigen F a (d.rightSplit.proj a x) :=
  d.right_eig_iff.mp (d.rightSplit.weight_proj _ _)

theorem right_ext (h : ∀ a, d.rightSplit.proj a x = d.rightSplit.proj a y) : x = y := by
  apply sub_eq_zero.mp
  apply d.rightSplit.zero_of_proj
  intro a
  rw [map_sub,h,sub_self]

def evenWeight (a : F.P) : Prop := ∃ b, a = -(b+b)

open Classical

private def evenPart (x : A) :=
  ∑ a ∈ d.rightSplit.support x, if evenWeight a then d.rightSplit.proj a x else 0

private theorem proj_evenPart (a : F.P) (x : A) :
    d.rightSplit.proj a (d.evenPart x) =
      if evenWeight a then d.rightSplit.proj a x else 0 := by
  rw [evenPart,map_sum,Finset.sum_eq_single a]
  · split
    · exact d.rightSplit.proj_same (d.rightSplit.weight_proj _ _)
    exact map_zero _
  · intro b _ h
    split
    · exact d.rightSplit.proj_other h.symm (d.rightSplit.weight_proj _ _)
    exact map_zero _
  intro ha
  rw [show d.rightSplit.proj a x = 0 from d.rightSplit.zero_outside ha,ite_self,map_zero]

def evenProject : Module.End K A where
  toFun := d.evenPart
  map_add' x y := by
    apply d.right_ext
    intro a
    rw [d.proj_evenPart,map_add,map_add,d.proj_evenPart,d.proj_evenPart]
    split <;> simp
  map_smul' c x := by
    apply d.right_ext
    intro a
    rw [d.proj_evenPart,map_smul,map_smul,d.proj_evenPart]
    split <;> simp

theorem proj_evenProject (a : F.P) (x : A) :
    d.rightSplit.proj a (d.evenProject x) =
      if evenWeight a then d.rightSplit.proj a x else 0 := d.proj_evenPart a x

theorem evenProject_eig (hx : Eigen F a x) :
    d.evenProject x = if evenWeight a then x else 0 := by
  have he := d.right_eig_iff.mpr hx
  apply d.right_ext
  intro b
  rw [d.proj_evenProject]
  by_cases h : b = a
  · subst b
    rw [d.rightSplit.proj_same he]
    split
    · exact (d.rightSplit.proj_same he).symm
    exact (map_zero _).symm
  rw [d.rightSplit.proj_other h he,ite_self]
  split
  · exact (d.rightSplit.proj_other h he).symm
  exact (map_zero _).symm

theorem evenProject_left (g : G.Point K) (x : A) :
    d.evenProject (G.regularL g x) = G.regularL g (d.evenProject x) := by
  rw [← d.rightSplit.sum_proj x,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := d.right_eig a x
  rw [d.evenProject_eig (he.left g),d.evenProject_eig he]
  split
  · rfl
  exact (map_zero _).symm

omit [Infinite K] in
private theorem even_shift (a b : F.P) : evenWeight ((a+a)+b) ↔ evenWeight b := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨a+c,by rw [eq_sub_iff_add_eq'.mpr hc];abel⟩
  rintro ⟨c,rfl⟩
  exact ⟨c-a,by abel⟩

omit [Infinite K] in
private theorem eigen_mul (hx : Eigen F a x) (hy : Eigen F b y) :
    Eigen F (a+b) (x*y) := by
  intro t
  rw [show G.regularR (F.T.τ t) (x*y) =
    G.regularR (F.T.τ t) x * G.regularR (F.T.τ t) y from map_mul (G.rightPull _) _ _,
    hx,hy,smul_mul_assoc,mul_smul_comm,smul_smul,character_add,Units.val_mul]

private theorem evenProject_mul_eig (hx : Eigen F a x) (hy : Eigen F b y) :
    d.evenProject (x^2*y) = x^2 * d.evenProject y := by
  rw [pow_two,d.evenProject_eig (eigen_mul (eigen_mul hx hx) hy),d.evenProject_eig hy]
  simp only [even_shift]
  split <;> simp

variable [CharP K 2]

omit [Infinite K] in
theorem sum_squares (K : Type) [Field K] [CharP K 2] [Algebra K A] {ι : Type} (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, (f i)^2 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,pow_two,zero_mul]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,AffineGroup.add_sq K,ih]

theorem evenProject_mul (x y : A) :
    d.evenProject (x^2*y) = x^2 * d.evenProject y := by
  rw [← d.rightSplit.sum_proj x,sum_squares (K := K),Finset.sum_mul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← d.rightSplit.sum_proj y,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => d.evenProject_mul_eig (d.right_eig a x) (d.right_eig b y)

end CharTwo.AffineGroup.Flag.Data
