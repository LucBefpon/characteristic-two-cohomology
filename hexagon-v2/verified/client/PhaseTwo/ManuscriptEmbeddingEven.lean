import PhaseTwo.TraceConstruction

/-!
# Borel extraction is an infinitesimal operator

The even projection is a product of one minus toral derivatives.
This permits fractional modules with no rational action of the whole
group to be used in the compatibility argument.
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [CharP K 2] [IsAlgClosed K]

def axis (F : G.Flag) (i : Fin F.rank) : G.lie := F.T.orbitAxes (Pi.single i 1)

def project (F : G.Flag) (l : List (Fin F.rank)) : Module.End K A :=
  (l.map fun i => (1 : Module.End K A) - field G (axis F i)).prod

omit [CharP K 2] in
theorem char_axis (i : Fin F.rank) (a : F.P) :
    F.T.dChar a (axis F i) = (a i : K) := by
  rw [axis,F.T.orbitAxes_char]
  simp [Pi.single_apply]

theorem project_eigen (sep : G.separating) (l : List (Fin F.rank))
    {a : F.P} {x : A} (hx : Eigen F a x) :
    project F l x = if ∀ i ∈ l, Even (a i) then x else 0 := by
  induction l with
  | nil => simp [project,one_apply_eq_self]
  | cons i l ih =>
    change project F l x - field G (axis F i) (project F l x) = _
    rw [ih]
    by_cases h : ∀ j ∈ l, Even (a j)
    · rw [ite_eq_left h,hx.tangent sep (show axis F i ∈ subgroupLie F.T.τ.range from F.T.orbitAxes_mem (Pi.single i 1)),char_axis]
      by_cases he : Even (a i)
      · have he' : ∀ j ∈ i::l, Even (a j) := by simpa only [List.forall_mem_cons] using And.intro he h
        obtain ⟨u,hu⟩ := he
        rw [ite_eq_left he',hu,Int.cast_add,CharTwo.add_self_eq_zero,zero_smul,sub_zero]
      have ho := (Int.even_or_odd (a i)).resolve_left he
      obtain ⟨u,hu⟩ := ho
      rw [ite_eq_right (fun h' => he (h' i (List.mem_cons_self))),hu,Int.cast_add,Int.cast_mul,
        Int.cast_ofNat,Int.cast_one,CharTwo.two_eq_zero,zero_mul,zero_add,one_smul,sub_self]
    rw [ite_eq_right h,map_zero,sub_zero,ite_eq_right (fun h' => h fun j hj => h' j (List.mem_cons_of_mem _ hj))]

omit [IsAlgClosed K] [CharP K 2] in
theorem even_iff (a : F.P) : evenWeight a ↔ ∀ i, Even (a i) := by
  constructor
  · rintro ⟨b,rfl⟩ i
    exact ⟨-b i,by simp⟩
  intro h
  choose b hb using h
  exact ⟨-b,funext fun i => by simpa [neg_add] using hb i⟩

theorem even_project (sep : G.separating) (d : F.Data) (x : A) :
    d.evenProject x = project F Finset.univ.toList x := by
  rw [←d.rightSplit.sum_proj x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [d.evenProject_eig (d.right_eig a x),project_eigen sep _ (d.right_eig a x)]
  simp only [Finset.mem_toList,Finset.mem_univ,forall_const,even_iff]

theorem extraction (p : d.RootGroups) (sep : G.separating) (M : Submodule K A)
    (h : ∀ v : G.lie, ∀ x ∈ M, field G v x ∈ M) {x : A} (hx : x ∈ M) :
    borel p x ∈ M := by
  have ht (l : List (Fin F.rank)) : project F l x ∈ M := by
    induction l with
    | nil => exact hx
    | cons i l ih => exact M.sub_mem ih (h (axis F i) _ ih)
  have he : d.evenProject x ∈ M := by rw [even_project sep]; exact ht _
  have hr (l : List ↥d.roots) : p.P l (d.evenProject x) ∈ M := by
    induction l with
    | nil => exact he
    | cons i l ih => exact h (p.rootE i) _ ih
  exact hr _

end
end PhaseTwo.ManuscriptEmbedding
