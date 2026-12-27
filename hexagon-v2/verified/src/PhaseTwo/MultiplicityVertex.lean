import PhaseTwo.MultiplicityTail

/-!
# Jets on a homogeneous quotient of an adic tangent ring
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R} {f : Tangent m →ₐ[K] B}

def vertex (f : Tangent m →ₐ[K] B) : Ideal B := (high K m 1).map f.toRingHom

theorem vertex_power (hf : Function.Surjective f) (q : ℕ) (b : B) :
    b ∈ (vertex f)^q ↔ ∃ x, Above q x ∧ f x = b := by
  rw [vertex,← Ideal.map_pow,← high_pow K m q,Ideal.mem_map_iff_of_surjective f.toRingHom hf]
  rfl

theorem vertex_mem (hf : Function.Surjective f) (b : B) :
    b ∈ vertex f ↔ ∃ x, proj (adic m) 0 x = 0 ∧ f x = b := by
  rw [← pow_one (vertex f),vertex_power hf]
  exact exists_congr fun x => and_congr_left' ⟨fun h => h _ (by decide),by
    intro h i hi
    rwa [show i = 0 by omega]⟩

theorem vertex_rational (hm : Rational K m) (hf : Function.Surjective f) :
    Rational K (vertex f) := by
  intro b
  obtain ⟨x,rfl⟩ := hf b
  obtain ⟨a,ha,he⟩ := mem_piece.mp (project_piece (K := K) 0 x)
  obtain ⟨c,hc⟩ := hm a
  refine ⟨c,(vertex_mem hf _).mpr ⟨x - algebraMap K (Tangent m) c,?_,?_⟩⟩
  · rw [map_sub,← he,gr_algebraMap,proj_term,ite_eq_left rfl,sub_eq_zero]
    exact (term_eq_iff (adic m) _ _).mpr (by simpa [adic] using hc)
  rw [map_sub,f.commutes]

def jetSymbol (f : Tangent m →ₐ[K] B) (q : ℕ) :
    piece K m q →ₗ[K] (B ⧸ (vertex f)^(q+1)) :=
  ((Ideal.Quotient.mkₐ K _).comp f).toLinearMap.domRestrict _

theorem jetSymbol_kernel (hf : Function.Surjective f) (hg : Graded (RingHom.ker f)) (q : ℕ) :
    (jetSymbol f q).ker = relations K (RingHom.ker f) q := by
  ext y
  rw [LinearMap.mem_ker,mem_relations,RingHom.mem_ker]
  change Ideal.Quotient.mk _ (f y.val) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,vertex_power hf]
  constructor
  · rintro ⟨x,hx,he⟩
    have hz : y.val - x ∈ RingHom.ker f := by rw [RingHom.mem_ker,map_sub,he,sub_self]
    have hh := hg _ hz q
    rwa [map_sub,project_eq y.property,hx _ q.lt_succ_self,sub_zero,RingHom.mem_ker] at hh
  intro hy
  exact ⟨0,Above.zero m _,(map_zero f).trans hy.symm⟩

theorem jetSymbol_range (hf : Function.Surjective f) (q : ℕ) :
    (jetSymbol f q).range = (jetMap K (vertex f) q).ker := by
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    exact (jetMap_zero (K := K) (m := vertex f) q (f x.val)).mpr
      ((vertex_power hf _ _).mpr ⟨_,Above.of_piece x.property le_rfl,rfl⟩)
  intro hz
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ z
  obtain ⟨x,hx,rfl⟩ := (vertex_power hf _ _).mp ((jetMap_zero q b).mp hz)
  refine ⟨⟨_,project_piece q x⟩,?_⟩
  change Ideal.Quotient.mk _ (f (proj (adic m) q x)) = Ideal.Quotient.mk _ (f x)
  apply Eq.symm
  rw [← sub_eq_zero,← map_sub,← map_sub,Ideal.Quotient.eq_zero_iff_mem,vertex_power hf]
  exact ⟨_,remainder K hx,rfl⟩

theorem vertex_jet_count [Algebra.FiniteType K R] [Algebra.FiniteType K B]
    (hm : Rational K m) (hf : Function.Surjective f) (hg : Graded (RingHom.ker f)) :
    hilbertSamuel K (vertex f) = count K (RingHom.ker f) := by
  have hv := vertex_rational hm hf
  funext q
  induction q with
  | zero => rw [hilbert_zero,count_zero]
  | succ q ih =>
    let := hm.finite_piece q
    have he := (jetSymbol f q).finrank_range_add_finrank_ker
    rw [jetSymbol_kernel hf hg,jetSymbol_range hf] at he
    rw [hv.hilbert_succ,ih,count_succ,layer]
    omega

end
end PhaseTwo.Multiplicity
