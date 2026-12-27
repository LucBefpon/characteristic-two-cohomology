import PhaseTwo.ManuscriptEarlyCartanLines

/-! # Contraction with the prescribed highest lines on each height quotient -/

namespace PhaseTwo.Manuscript.Cartan
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open CharTwo.Vertex CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Manuscript.Hull
open CharTwo.Extension.FaceCartan (cartanFaceFamily cartanFace)
open AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {L : AddSubgroup F.P} {X : G.AlgebraAction B}
    {a b : F.P} {m n : ℤ} {x y : B}

theorem sections_ext {z w : sections d J L}
    (h : ∀ i : face d J, z.val.val.coeff i = w.val.val.coeff i) : z = w :=
  Subtype.ext (Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext h)))

namespace UpperIso
variable (e : UpperIso d J L X)

def coefficient (m : ℤ) (x : d.W X.rep m) (i : face d J) : G.Point K → K :=
  if d.height i.val = m then (fun g => e.scalar i (value d X.rep i.val g x.val)) else 0

theorem coefficient_finite (x : d.W X.rep m) : (Function.support (e.coefficient m x)).Finite := by
  obtain ⟨S,hS⟩ := value_support d X.rep x.val
  refine (S.finite_toSet.preimage (f := fun i : face d J => i.val)
    Subtype.val_injective.injOn).subset ?_
  intro i hi
  by_contra hn
  apply hi
  rw [coefficient]
  split
  · funext g
    rw [hS i.val hn,map_zero]
    rfl
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

include red in
theorem coefficient_mem (x : d.W X.rep m) (i : face d J) :
    e.coefficient m x i ∈ d.nabla i.val := by
  rw [coefficient]
  split
  · next hi =>
    exact section_mem red (show x.val ∈ d.W X.rep (d.height i.val) by rw [hi]; exact x.property)
      (e.scalar i)
  exact Submodule.zero_mem _

/-- The projection of one height step to the actual lattice-cut algebra.
The choice away from each highest line is irrelevant. -/
def top (m : ℤ) : d.W X.rep m →ₗ[K] sections d J L where
  toFun x := ⟨⟨.ofCoeff (Finsupp.ofSupportFinite _ (e.coefficient_finite x)),
    e.coefficient_mem red x⟩,(mem_sections d J L _).mpr fun i hi => by
      change e.coefficient m x i = 0
      rw [coefficient,e.scalar_off i hi]
      split <;> rfl⟩
  map_add' x y := by
    apply sections_ext
    intro i
    change e.coefficient m (x+y) i = e.coefficient m x i + e.coefficient m y i
    unfold coefficient
    split
    · funext g
      rw [Submodule.coe_add,map_add,map_add,Pi.add_apply]
    exact (zero_add _).symm
  map_smul' c x := by
    apply sections_ext
    intro i
    change e.coefficient m (c • x) i = c • e.coefficient m x i
    unfold coefficient
    split
    · funext g
      rw [Submodule.coe_smul,map_smul,map_smul,Pi.smul_apply]
    exact (smul_zero _).symm

theorem top_coeff (x : d.W X.rep m) (i : face d J) :
    (e.top red m x).val.val.coeff i =
      if d.height i.val = m then (fun g => e.scalar i (value d X.rep i.val g x.val)) else 0 := rfl

theorem top_zero (x : d.W X.rep m) :
    e.top red m x = 0 ↔ x.val ∈ d.W X.rep (m-1) := by
  rw [prev_iff x.property]
  constructor
  · intro hz i g
    by_contra hne
    have hh := value_highest (a := i.val)
      (show x.val ∈ d.W X.rep (d.height i.val) by rw [i.property]; exact x.property) g
    have hi := e.support red hh hne
    let j : face d J := ⟨i.val,hi.1⟩
    have h := e.top_coeff red x j
    rw [hz,ite_eq_left i.property] at h
    have h0 : e.scalar j (value d X.rep i.val g x.val) = 0 := (congrFun h g).symm
    have he := e.scalar_line red j hi.2 hh
    rw [h0,zero_smul] at he
    exact hne he.symm
  intro h
  apply sections_ext
  intro i
  rw [top_coeff]
  split
  · next hi =>
    funext g
    rw [h ⟨i.val,hi⟩ g,map_zero]
    rfl
  rfl

/-- Restrict the indexed sum of regular functions to a single group element. -/
def atGroup (d : F.Data) (J : Finset F.P) (L : AddSubgroup F.P) (g : G.Point K) :
    sections d J L →ₐ[K] AddMonoidAlgebra K (face d J) :=
  (mapAlgHom (face d J) (Pi.evalAlgHom K (fun _ => K) g)).comp
    ((cartanFaceFamily d J).sums.val.comp (sections d J L).val)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem atGroup_coeff (g : G.Point K) (z : sections d J L) (i : face d J) :
    (atGroup d J L g z).coeff i = z.val.val.coeff i g := by
  rw [atGroup,AlgHom.comp_apply,coeff_mapAlgHom]
  rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem atGroup_ext {z w : sections d J L}
    (h : ∀ g, atGroup d J L g z = atGroup d J L g w) : z = w := by
  apply sections_ext
  intro i
  funext g
  rw [← atGroup_coeff,← atGroup_coeff,h]

def sample (m : ℤ) : d.W X.rep m →ₗ[K] AddMonoidAlgebra K (face d J) :=
  (atGroup d J L 1).toLinearMap.comp (e.top red m)

theorem sample_coeff (x : d.W X.rep m) (i : face d J) :
    (e.sample red m x).coeff i =
      if d.height i.val = m then e.scalar i ((d.split X.rep).proj i.val x.val) else 0 := by
  change (atGroup d J L 1 _).coeff i = _
  rw [atGroup_coeff,top_coeff]
  split
  · change e.scalar i (Hull.value d X.rep i.val 1 x.val) = _
    rw [Hull.value,LinearMap.comp_apply,inv_one,map_one,one_apply_eq_self]
  rfl

theorem sample_act (g : G.Point K) (x : d.W X.rep m) :
    atGroup d J L g (e.top red m x) =
      e.sample red m ⟨X.act g⁻¹ x.val,d.W_act X x.property g⁻¹⟩ := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [atGroup_coeff,top_coeff,sample_coeff]
  split
  · change e.scalar i (Hull.value d X.rep i.val g x.val) = _
    rw [Hull.value,LinearMap.comp_apply,X.act_rep]
  rfl

end UpperIso

end
end PhaseTwo.Manuscript.Cartan
