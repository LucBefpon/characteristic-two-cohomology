import CharTwo.VertexMatrixConeCoordinates

/-! # Theorem 12.6, translation by the identity

Use the two polynomial ideals on matrices before taking radicals.
The comparison applies to all test algebras. For the interleaved
symplectic form in characteristic two, the third presentation uses
the symmetric matrix of Proposition 12.1.
-/

namespace PhaseTwo.ManuscriptLate.Symplectic
noncomputable section
open CharTwo CharTwo.AffineGroup.Representation
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype ι] [DecidableEq ι]

/-- Use the universal quotient points in both directions. -/
private def compare {P : Type} [CommRing P] [Algebra K P]
    (I J : Ideal P) (u : P →ₐ[K] P) (hu : u.comp u = AlgHom.id K P)
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (p : P →ₐ[K] S),
      I ≤ RingHom.ker (p.comp u) ↔ J ≤ RingHom.ker p) :
    (P ⧸ I) ≃ₐ[K] (P ⧸ J) := by
  let q := Ideal.Quotient.mkₐ K I
  let r := Ideal.Quotient.mkₐ K J
  have hq : I ≤ RingHom.ker q := fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hr : J ≤ RingHom.ker r := fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let f := Ideal.Quotient.liftₐ I (r.comp u) (fun _ hx => (h r).mpr hr hx)
  have hg : J ≤ RingHom.ker (q.comp u) := by
    apply (h (q.comp u)).mp
    rwa [AlgHom.comp_assoc,hu,AlgHom.comp_id]
  let g := Ideal.Quotient.liftₐ J (q.comp u) (fun _ hx => hg hx)
  have hh (x : P) : u (u x) = x := DFunLike.congr_fun hu x
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.ext
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K J x
    exact congrArg r (hh a)
  · apply AlgHom.ext
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
    exact congrArg q (hh a)

omit [Fintype ι] [DecidableEq ι] in
private theorem diff_iff {S : Type} [CommRing S] [Algebra K S]
    (P Q : Matrix ι ι S) (p : S →ₐ[K] R) :
    zeroEntries (P - Q) ≤ RingHom.ker p ↔ P.map p = Q.map p := by
  rw [zeroEntries_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [Matrix.map_apply,Matrix.sub_apply,map_sub,Matrix.zero_apply,sub_eq_zero]

abbrev form (J : Matrix ι ι K) (S : Type) [CommRing S] [Algebra K S] :=
  J.map (algebraMap K S)

def groupIdeal (J : Matrix ι ι K) : Ideal (MatPoly ι K) :=
  let Y := variableMatrix ι K
  let j := form J (MatPoly ι K)
  zeroEntries (Y.transpose * j * Y - j) ⊔ zeroEntries (Y * Y - 1)

def lieIdeal (J : Matrix ι ι K) : Ideal (MatPoly ι K) :=
  let X := variableMatrix ι K
  let j := form J (MatPoly ι K)
  zeroEntries (X.transpose * j - j * X) ⊔ zeroEntries (X * X)

def symmetricIdeal (J : Matrix ι ι K) : Ideal (MatPoly ι K) :=
  let Z := variableMatrix ι K
  zeroEntries (Z.transpose - Z) ⊔ zeroEntries (Z * form J (MatPoly ι K) * Z)

omit [Fintype ι] [DecidableEq ι] in
private theorem form_map (J : Matrix ι ι K) (p : MatPoly ι K →ₐ[K] R) :
    (form J (MatPoly ι K)).map p = form J R :=
  Matrix.ext fun i j => p.commutes (J i j)

omit [Fintype ι] [DecidableEq ι] in
private theorem trans_map (X : Matrix ι ι (MatPoly ι K)) (p : MatPoly ι K →ₐ[K] R) :
    X.transpose.map p = (X.map p).transpose := rfl

abbrev value (p : MatPoly ι K →ₐ[K] R) := (variableMatrix ι K).map p

theorem group_test (J : Matrix ι ι K) (p : MatPoly ι K →ₐ[K] R) :
    groupIdeal J ≤ RingHom.ker p ↔
      (value p).transpose * form J R * value p = form J R ∧ value p * value p = 1 := by
  simp only [groupIdeal,sup_le_iff,diff_iff,Matrix.map_mul,trans_map,form_map,
    Matrix.map_one p (map_zero p) (map_one p),value]

omit [DecidableEq ι] in
theorem lie_test (J : Matrix ι ι K) (p : MatPoly ι K →ₐ[K] R) :
    lieIdeal J ≤ RingHom.ker p ↔
      (value p).transpose * form J R = form J R * value p ∧ value p * value p = 0 := by
  simp only [lieIdeal,sup_le_iff,diff_iff]
  simp only [zeroEntries_iff,Matrix.map_mul,trans_map,form_map,value]

omit [DecidableEq ι] in
theorem symmetric_test (J : Matrix ι ι K) (p : MatPoly ι K →ₐ[K] R) :
    symmetricIdeal J ≤ RingHom.ker p ↔
      (value p).transpose = value p ∧ value p * form J R * value p = 0 := by
  simp only [symmetricIdeal,sup_le_iff,diff_iff]
  simp only [zeroEntries_iff,Matrix.map_mul,trans_map,form_map,value]

def shift (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] : MatPoly ι K →ₐ[K] MatPoly ι K :=
  evalMatrix (1 + variableMatrix ι K)

theorem value_shift (p : MatPoly ι K →ₐ[K] R) :
    value (p.comp (shift ι K)) = 1 + value p := by
  rw [shift,evalMatrix_comp,value,variableMatrix_eval]
  ext i j
  simp only [Matrix.map_apply,Matrix.add_apply,map_add,Matrix.one_apply,value]
  split <;> simp

variable [CharP K 2]

theorem shift_test (J : Matrix ι ι K) (p : MatPoly ι K →ₐ[K] R) :
    groupIdeal J ≤ RingHom.ker (p.comp (shift ι K)) ↔ lieIdeal J ≤ RingHom.ker p := by
  rw [group_test,lie_test,value_shift]
  let X := value p
  let Y := 1 + X
  let j := form J R
  have hy : Y * Y = 1 ↔ X * X = 0 := by
    unfold Y
    rw [add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,add_assoc,
      ← add_assoc X X,twice K,zero_add,add_eq_left]
  have hm : Y.transpose * j = j * Y ↔ X.transpose * j = j * X := by
    unfold Y
    rw [Matrix.transpose_add,Matrix.transpose_one,add_mul,mul_add,one_mul,mul_one,add_right_inj]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨hm.mp ?_,hy.mp h₂⟩
    calc
      Y.transpose * j = Y.transpose * j * (Y * Y) := by rw [h₂,mul_one]
      _ = j * Y := by rw [← mul_assoc,h₁]
  rintro ⟨h₁,h₂⟩
  have hs := hy.mpr h₂
  refine ⟨?_,hs⟩
  change Y.transpose * j * Y = j
  rw [hm.mpr h₁,mul_assoc,hs,mul_one]

def groupLie (J : Matrix ι ι K) :
    (MatPoly ι K ⧸ groupIdeal J) ≃ₐ[K] (MatPoly ι K ⧸ lieIdeal J) :=
  compare _ _ (shift ι K) (by
    rw [evalMatrix_unique (shift ι K |>.comp (shift ι K))]
    have he : value ((shift ι K).comp (shift ι K)) = value (AlgHom.id K (MatPoly ι K)) := by
      rw [value_shift]
      change 1 + (variableMatrix ι K).map (evalMatrix (1 + variableMatrix ι K)) = variableMatrix ι K
      rw [variableMatrix_eval,← add_assoc,twice K,zero_add]
    exact (congrArg evalMatrix he).trans (evalMatrix_unique _).symm)
    (fun p => shift_test J p)

def timesForm (J : Matrix ι ι K) : MatPoly ι K →ₐ[K] MatPoly ι K :=
  evalMatrix (variableMatrix ι K * form J (MatPoly ι K))

omit [CharP K 2] [DecidableEq ι] in
theorem value_times (J : Matrix ι ι K) (p : MatPoly ι K →ₐ[K] R) :
    value (p.comp (timesForm J)) = value p * form J R := by
  rw [timesForm,evalMatrix_comp,value,variableMatrix_eval,Matrix.map_mul,form_map]

omit [CharP K 2] in
theorem form_square (J : Matrix ι ι K) (h : J * J = 1)
    (R : Type) [CommRing R] [Algebra K R] : form J R * form J R = 1 := by
  rw [form,← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)]

omit [CharP K 2] in
theorem times_test (J : Matrix ι ι K) (ht : J.transpose = J) (hs : J * J = 1)
    (p : MatPoly ι K →ₐ[K] R) :
    lieIdeal J ≤ RingHom.ker (p.comp (timesForm J)) ↔ symmetricIdeal J ≤ RingHom.ker p := by
  have he : (form J R).transpose = form J R := congrArg (fun M : Matrix ι ι K => form M R) ht
  have hj := form_square J hs R
  have hl (X Y : Matrix ι ι R) : form J R * X = form J R * Y ↔ X = Y := by
    refine ⟨fun h => ?_,congrArg (form J R * ·)⟩
    have hh := congrArg (form J R * ·) h
    rwa [← mul_assoc,← mul_assoc,hj,one_mul,one_mul] at hh
  have hr (X Y : Matrix ι ι R) : X * form J R = Y * form J R ↔ X = Y := by
    refine ⟨fun h => ?_,congrArg (· * form J R)⟩
    have hh := congrArg (· * form J R) h
    rwa [mul_assoc,mul_assoc,hj,mul_one,mul_one] at hh
  rw [lie_test,symmetric_test,value_times,Matrix.transpose_mul,he,
    ← mul_assoc (form J R) (value p),hr,hl,← mul_assoc]
  exact and_congr Iff.rfl ((congrArg (fun Y => value p * form J R * value p * form J R = Y)
    (zero_mul (form J R)).symm).to_iff.trans (hr _ 0))

def lieSymmetric (J : Matrix ι ι K) (ht : J.transpose = J) (hs : J * J = 1) :
    (MatPoly ι K ⧸ lieIdeal J) ≃ₐ[K] (MatPoly ι K ⧸ symmetricIdeal J) :=
  compare _ _ (timesForm J) (by
    rw [evalMatrix_unique ((timesForm J).comp (timesForm J))]
    have he : value ((timesForm J).comp (timesForm J)) = value (AlgHom.id K (MatPoly ι K)) := by
      rw [value_times]
      change (variableMatrix ι K).map (evalMatrix (variableMatrix ι K * form J (MatPoly ι K))) *
        form J (MatPoly ι K) = variableMatrix ι K
      rw [variableMatrix_eval,mul_assoc,form_square J hs,mul_one]
    exact (congrArg evalMatrix he).trans (evalMatrix_unique _).symm)
    (fun p => times_test J ht hs p)

def groupSymmetric (J : Matrix ι ι K) (ht : J.transpose = J) (hs : J * J = 1) :
    (MatPoly ι K ⧸ groupIdeal J) ≃ₐ[K] (MatPoly ι K ⧸ symmetricIdeal J) :=
  (groupLie J).trans (lieSymmetric J ht hs)

omit [CharP K 2] in
theorem empty_reduced [IsEmpty ι] (J : Matrix ι ι K) :
    IsReduced (MatPoly ι K ⧸ lieIdeal J) ∧ IsReduced (MatPoly ι K ⧸ groupIdeal J) := by
  have h (X : Matrix ι ι (MatPoly ι K)) : zeroEntries X = ⊥ := by
    apply bot_unique
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,_⟩,_⟩
    exact isEmptyElim i
  have hl : lieIdeal J = ⊥ := by simp only [lieIdeal,h,sup_idem]
  have hg : groupIdeal J = ⊥ := by simp only [groupIdeal,h,sup_idem]
  rw [hl,hg,and_self]
  infer_instance

end
end PhaseTwo.ManuscriptLate.Symplectic
