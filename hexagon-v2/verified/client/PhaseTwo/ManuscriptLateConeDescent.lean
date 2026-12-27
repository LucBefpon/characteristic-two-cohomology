import PhaseTwo.ManuscriptLateConeTorsor
import PhaseTwo.ManuscriptEarlyDescent
import PhaseTwo.ManuscriptNormalDivides

/-! # Corollary 12.5, descent through the finite nullcone torsor

Purity lets one solve a finite system over the base whenever it can
be solved upstairs. Apply this to the relations for a linear retraction.
Normality descends by divisibility, Gorensteinness by the flat splitting.
-/
namespace PhaseTwo.ManuscriptLate.ConeDescent
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen CharTwo.Vertex
open PhaseTwo.DerivedCover
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {R S I J : Type} [CommRing R] [CommRing S] [Algebra R S]

private theorem solve [Fintype I] [Fintype J] (h : Pure R S)
    (x : I → S) (v : J → I → R) (b : J → R)
    (hb : ∀ j, ∑ i, v j i • x i = b j • (1:S)) :
    ∃ y : I → R, ∀ j, ∑ i, v j i • y i = b j := by
  classical
  let a : I → J → R := fun i j => v j i
  let P := Submodule.span R (Set.range a)
  let e : J → J → R := fun j => Pi.single j 1
  have hsum (s : S) (f : J → R) :
      s ⊗ₜ[R] (P.mkQ f) = ∑ j, (f j • s) ⊗ₜ[R] P.mkQ (e j) := by
    have hf : (∑ j, f j • e j) = f := by
      funext j
      simp [e,Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [← hf,map_sum,TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,TensorProduct.smul_tmul]
  have hm : b ∈ P := by
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ b = 0
    apply h ((J → R) ⧸ P)
    rw [map_zero,TensorProduct.mk_apply,hsum]
    simp_rw [← hb,TensorProduct.sum_tmul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have hi : P.mkQ (a i) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr
      (Submodule.subset_span (Set.mem_range_self i))
    exact (hsum (x i) (a i)).symm.trans (by rw [hi,TensorProduct.tmul_zero])
  obtain ⟨y,hy⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hm
  refine ⟨y,fun j => ?_⟩
  have he := congrFun hy j
  rw [Finset.sum_apply] at he
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans he

theorem pure_retraction [IsNoetherianRing R] [Module.Finite R S] (h : Pure R S) :
    ∃ u : S →ₗ[R] R, u 1 = 1 := by
  obtain ⟨n,x,hx⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let p := Fintype.linearCombination R x
  have hp : Function.Surjective p := by
    intro s
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (show s ∈ Submodule.span R (Set.range x) from hx.symm ▸ Submodule.mem_top)
    exact ⟨a,(Fintype.linearCombination_apply _ _ _).trans ha⟩
  obtain ⟨a,ha⟩ := hp 1
  obtain ⟨m,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := p.ker)
  let w : Option (Fin m) → Fin n → R
    | none => a
    | some j => (v j).val
  let b : Option (Fin m) → R
    | none => 1
    | some _ => 0
  have hb (j) : ∑ i, w j i • x i = b j • (1:S) := by
    rw [← Fintype.linearCombination_apply]
    cases j with
    | none => exact ha.trans (one_smul R _).symm
    | some j => exact (LinearMap.mem_ker.mp (v j).property).trans (zero_smul R _).symm
  obtain ⟨y,hy⟩ := solve h x w b hb
  let q := Fintype.linearCombination R y
  have hq (j) : q (w j) = b j := (Fintype.linearCombination_apply _ _ _).trans (hy j)
  have hk : p.ker ≤ q.ker := by
    intro x hx
    let t : p.ker := ⟨x,hx⟩
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (show t ∈ Submodule.span R (Set.range v) from hv.symm ▸ Submodule.mem_top)
    change q (p.ker.subtype t) = 0
    rw [← hu,map_sum,map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul,map_smul,show q (p.ker.subtype (v j)) = 0 from hq (.some j),smul_zero]
  let u := LinearMap.liftOfSurjective (M₃ := R) hp ⟨q,hk⟩
  have he : u (p a) = q a := LinearMap.equivOfSurjective_apply hp hk
  exact ⟨u,by rw [← ha,he]; exact hq none⟩

omit [Algebra R S] in
theorem descend [IsNoetherianRing R] [IsDomain R] [IsDomain S] (f : R →+* S)
    (hi : Function.Injective f) (hf : f.Finite) (h : Fppf f)
    (hn : IsIntegrallyClosed S) (hg : Gorenstein S) : IsIntegrallyClosed R ∧ Gorenstein R := by
  let := f.toAlgebra
  let : Module.Finite R S := hf
  have hff : Faithful R S := h.ff
  obtain ⟨u,hu⟩ := pure_retraction hff.pure
  refine ⟨ManuscriptNormal.normal_dvd f hi ?_,
    Manuscript.Descent.gorenstein_of_split_flat hff.flat u hu hg⟩
  rintro a b ⟨x,hx⟩
  have he : b • (1:S) = a • x := by
    rw [Algebra.smul_def,Algebra.smul_def,mul_one]
    exact hx
  refine ⟨u x,?_⟩
  have hh := congrArg u he
  rwa [map_smul,map_smul,hu,smul_eq_mul,smul_eq_mul,mul_one] at hh

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

theorem through_cover (hs : Semisimple L) (hc : SimplyConnected L) (red : G.Reductive)
    (hπ : CentralIsogeny π) (h : IsIntegrallyClosed L.Cone ∧ Gorenstein L.Cone) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  let := (Rep.paired_domains hs.reductive).1
  let := (Rep.paired_domains red).1
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let := Algebra.FiniteType.isNoetherianRing K G.Cone
  exact descend π.pullN.toRingHom (injective hs.reductive red hπ) (finite hs.reductive red hπ)
    (nullcone_torsor hs hc red hπ).1 h.1 h.2

end
end PhaseTwo.ManuscriptLate.ConeDescent
