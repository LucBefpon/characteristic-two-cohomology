import PhaseTwo.OrbitUpper
import PhaseTwo.OrbitGood
import PhaseTwo.DefectGoodSummand

/-!
# Highest lines detected in the face filtration

Every nonzero induced section in a stable subspace forces the corresponding
highest line to belong to that subspace. This also holds for proper faces.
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

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (u : Upper d J X) (e : Rows d J X) (r : Retract X Y)

def faceLine (i : face d J) : B :=
  (u.equiv.symm (AddMonoidAlgebra.single i 1)).val

theorem faceLine_ne (i : face d J) : faceLine u i ≠ 0 := by
  intro h
  have he : u.equiv.symm (AddMonoidAlgebra.single i 1) = 0 := Subtype.ext h
  rw [map_eq_zero_iff _ u.equiv.symm.injective] at he
  have hh := congrArg (fun a : AddMonoidAlgebra K (face d J) => a.coeff i) he
  simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same,
    AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,one_ne_zero] at hh

theorem faceLine_highest (i : face d J) :
    d.weights.Highest X.rep.onPoints i.val (faceLine u i) := by
  let z := u.equiv.symm (AddMonoidAlgebra.single i 1)
  refine ⟨(u.weight _ z).mpr ?_,fun g hg => (X.act_rep g z.val).trans (z.property g hg)⟩
  intro j hj
  rw [show z = _ from rfl,u.equiv.apply_symm_apply,AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne fun h => hj (congrArg Subtype.val h)

theorem faceLine_span {i : face d J} {x : B}
    (hh : d.weights.Highest X.rep.onPoints i.val x) : ∃ c : K, x = c • faceLine u i := by
  let z : X.upperFixed F := ⟨x,fun g hg => (X.act_rep g x).symm.trans (hh.2 g hg)⟩
  let c := (u.equiv z).coeff i
  refine ⟨c,congrArg Subtype.val (show z = c • u.equiv.symm (AddMonoidAlgebra.single i 1) from ?_)⟩
  apply u.equiv.injective
  rw [map_smul,u.equiv.apply_symm_apply,AddMonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  apply AddMonoidAlgebra.ext
  ext j
  rw [AddMonoidAlgebra.coeff_single]
  by_cases h : j = i
  · subst j
    rw [Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne h]
  exact (u.weight i.val z).mp hh.1 j (fun he => h (Subtype.ext he))

theorem slot_action (m : ℤ) (i : face d J) (x : d.W X.rep m) (g : G.Point K) :
    e.slot m i ⟨X.act g x.val,d.W_act X x.property g⟩ =
      inducedAct d.weights i.val g (e.slot m i x) :=
  Subtype.ext (funext (e.action m x.val x.property g i))

theorem slot_eigen {m : ℤ} {a : F.P} {x : d.W X.rep m} (hx : x.val ∈ d.weight X.rep a)
    (i : face d J) : e.slot m i x ∈ d.weights.eig (inducedAct d.weights i.val) a := by
  intro t ht
  rw [← slot_action,← map_smul]
  exact congrArg (e.slot m i) (Subtype.ext
    ((X.act_rep _ _).symm.trans ((d.weights.mem_eig _).mp hx t ht)))

theorem slot_height {m : ℤ} {x : d.W X.rep m} {i : face d J}
    (hn : e.slot m i x ≠ 0) : d.height i.val = m := by
  by_contra h
  exact hn (Subtype.ext ((e.height m (d.leading X m x.val x.property)).mpr ⟨x,rfl⟩ i h))

theorem slot_project {m : ℤ} {i : face d J} {x : d.W X.rep m}
    (hn : (e.slot m i x).val 1 ≠ 0) : (d.split X.rep).proj i.val x.val ≠ 0 := by
  let s := d.split X.rep
  let v (a : F.P) : d.W X.rep m := ⟨s.proj a x.val,d.proj_W X x.property a⟩
  let f : d.W X.rep m →ₗ[K] K := (LinearMap.proj (1 : G.Point K)).comp
    ((d.nabla i.val).subtype.comp (e.slot m i))
  have hsum : ∑ a ∈ s.support x.val, v a = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact s.sum_proj x.val
  intro he
  apply hn
  change f x = 0
  rw [← hsum,map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = i.val
  · rw [ha,show v i.val = 0 from Subtype.ext he,map_zero]
  by_contra h
  exact ha (section_at_identity (slot_eigen e (x := v a) (s.weight_proj a x.val) i) h)

theorem faceLine_mem_of_slot (p : d.SectionData) {P : Submodule K B}
    (hP : Weights.Stable X.rep.onPoints P) {m : ℤ} {x : d.W X.rep m} {i : face d J}
    (hx : x.val ∈ P) (hn : e.slot m i x ≠ 0) : faceLine u i ∈ P := by
  obtain ⟨y,hy⟩ : ∃ y, (e.slot m i x).val y ≠ 0 := by
    by_contra! h
    exact hn (Subtype.ext (funext h))
  let g := y⁻¹
  have hg : (d.split X.rep).proj i.val (X.act g x.val) ≠ 0 := by
    apply slot_project e (x := ⟨_,d.W_act X x.property y⁻¹⟩)
    rw [slot_action,inducedAct_apply,inv_inv,mul_one]
    exact hy
  have hp := (d.split X.rep).proj_mem (S := P) (fun t _ => hP t)
    ((X.act_rep g x.val) ▸ hP g x.val hx) i.val
  have hh := (d.split X.rep).proj_highest ((p.parameters.contracts p.positive).rational X.rep).1
    (d.W_act X x.property g) (i := i.val) (slot_height e hn)
  obtain ⟨c,hc⟩ := faceLine_span u hh
  rw [hc] at hp
  exact (P.smul_mem_iff (show c ≠ 0 from fun h => hg (hc.trans (by rw [h,zero_smul])))).mp hp


end PhaseTwo.Rep
