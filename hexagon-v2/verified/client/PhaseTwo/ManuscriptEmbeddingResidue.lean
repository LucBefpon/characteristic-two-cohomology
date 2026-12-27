import PhaseTwo.ManuscriptEmbeddingStalk

/-!
# Specialization to the generic point of the smaller orbit closure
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
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
    {L : Type} [Field L] [Algebra R E] [Algebra S L] {q : R →ₐ[K] S}
    {x x' : E} {y y' : L}

/-- A fraction defined at ker q and its value in the residue field. -/
def Residue (q : R →ₐ[K] S) (x : E) (y : L) : Prop :=
  ∃ a b : R, q b ≠ 0 ∧ x * algebraMap R E b = algebraMap R E a ∧
    y * algebraMap S L (q b) = algebraMap S L (q a)

variable [IsDomain S]

theorem residue_base (q : R →ₐ[K] S) (a : R) :
    Residue q (algebraMap R E a) (algebraMap S L (q a)) :=
  ⟨a,1,by simp,by simp,by simp⟩

theorem residue_one : Residue q (1 : E) (1 : L) :=
  ⟨1,1,by simp,by simp,by simp⟩

theorem residue_zero : Residue q (0 : E) (0 : L) :=
  ⟨0,1,by simp,by simp,by simp⟩

theorem Residue.mul (h : Residue q x y) (k : Residue q x' y') : Residue q (x*x') (y*y') := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hx',hy'⟩ := k
  exact ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,
    by rw [map_mul,mul_mul_mul_comm,hx,hx',map_mul],
    by rw [map_mul,map_mul,mul_mul_mul_comm,hy,hy',map_mul,map_mul]⟩

theorem Residue.add (h : Residue q x y) (k : Residue q x' y') : Residue q (x+x') (y+y') := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hx',hy'⟩ := k
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [add_mul,map_mul,←mul_assoc,hx,mul_comm (algebraMap R E b),←mul_assoc x',hx',
      map_add,map_mul,map_mul]
  rw [add_mul,map_mul,map_mul,←mul_assoc,hy,mul_comm (algebraMap S L (q b)),←mul_assoc y',hy',
    map_add,map_mul,map_mul,map_add,map_mul,map_mul]

variable [IsFractionRing S L] [IsDomain R] [IsFractionRing R E]

omit [IsDomain R] [IsDomain S] in
theorem Residue.inv (h : Residue q x y) (hy : y ≠ 0) : Residue q x⁻¹ y⁻¹ := by
  obtain ⟨a,b,hb,hx,h⟩ := h
  have ha : q a ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h
    exact mul_ne_zero hy (mt IsFractionRing.to_map_eq_zero_iff.mp hb) h
  have hx' : x ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hx
    exact ha ((congrArg q (IsFractionRing.to_map_eq_zero_iff.mp hx.symm)).trans (map_zero q))
  exact ⟨b,a,ha,by rw [←hx,inv_mul_cancel_left₀ hx'],by rw [←h,inv_mul_cancel_left₀ hy]⟩

omit [IsFractionRing S L] [IsDomain R] [IsDomain S] [IsFractionRing R E] in
theorem Residue.present (h : Residue q x y) :
    ∃ a b : R, q b ≠ 0 ∧ x * algebraMap R E (b^2) = algebraMap R E a ∧
      y * algebraMap S L ((q b)^2) = algebraMap S L (q a) := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  exact ⟨a*b,b,hb,by rw [sq,map_mul,←mul_assoc,hx,map_mul],
    by rw [sq,map_mul,←mul_assoc,hy,map_mul,map_mul]⟩

omit [IsDomain R] [IsDomain S] in
theorem Residue.unique (h : Residue q x y) (k : Residue q x y') : y = y' := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hx',hy'⟩ := k
  have ha : a*d = c*b := by
    apply IsFractionRing.injective R E
    rw [map_mul,map_mul,←hx,←hx',mul_assoc,mul_assoc,mul_comm (algebraMap R E b)]
  apply mul_right_cancel₀ (mul_ne_zero
    (show algebraMap S L (q b) ≠ 0 from mt IsFractionRing.to_map_eq_zero_iff.mp hb)
    (show algebraMap S L (q d) ≠ 0 from mt IsFractionRing.to_map_eq_zero_iff.mp hd))
  rw [←mul_assoc,hy,←map_mul,←map_mul,ha,map_mul,map_mul,mul_comm (algebraMap S L (q b)),
    ←mul_assoc y',hy']

omit [IsDomain R] in
theorem specialized (hq : Function.Surjective q) (y : L) : ∃ x : E, Residue q x y := by
  obtain ⟨a,b,hb,he⟩ := Jacobson.clear_square S y
  obtain ⟨c,rfl⟩ := hq a
  obtain ⟨d,hd⟩ := hq (b^2)
  have hn : d ≠ 0 := fun h => pow_ne_zero 2 hb (hd.symm.trans ((congrArg q h).trans (map_zero q)))
  exact ⟨algebraMap R E c / algebraMap R E d,c,d,hd.symm ▸ pow_ne_zero _ hb,
    div_mul_cancel₀ _ (mt IsFractionRing.to_map_eq_zero_iff.mp hn),by rw [hd,he]⟩

end
end PhaseTwo.ManuscriptEmbedding
