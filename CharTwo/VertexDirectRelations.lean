import CharTwo.VertexDirectFree

/-!
# Homogeneous relations and descent from a free presentation
-/
namespace CharTwo.Canonical.Direct.Presentation
noncomputable section
set_option autoImplicit false
variable {K R M N σ : Type} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {U : IndexedAlgebra K R ℤ} {L : Internal U} (P : Presentation L M)

variable [Fintype σ]

theorem sum_entry (v : σ → P.relations) (x : σ → R) (i : P.index) :
    (Fintype.linearCombination R v x).val i = ∑ s, x s * (v s).val i := by
  rw [Fintype.linearCombination_apply]
  change P.relations.subtype _ i = _
  rw [map_sum,Finset.sum_apply]
  rfl

theorem projected_relation (w : σ → ℤ) (v : σ → P.relations)
    (hv : ∀ s, P.Pure (w s) (v s)) (x : σ → R)
    (hx : Fintype.linearCombination R v x = 0) (q : ℤ) :
    Fintype.linearCombination R v (part L w q x) = 0 := by
  apply Subtype.ext
  funext i
  rw [sum_entry]
  have e : (∑ s, x s * (v s).val i) = 0 := by rw [←sum_entry,hx];rfl
  have e' := congrArg (L.proj (q-P.weight i)) e
  rw [map_sum,map_zero] at e'
  refine (Finset.sum_congr rfl fun s _ => ?_).trans e'
  rw [mul_comm (x s),L.times (hv s i),show q-P.weight i-(w s-P.weight i) = q-w s by omega,
    mul_comm ((v s).val i)]
  rfl

theorem next [IsNoetherianRing R] :
    ∃ Q : Presentation L P.relations, ∀ s, P.Pure (Q.weight s) (Q.vector s) := by
  obtain ⟨σ,hσ,w,v,hv,hs⟩ := P.homogeneous_family
  let := hσ
  exact ⟨⟨σ,w,v,hs,P.projected_relation w v hv⟩,hv⟩

theorem ext {f g : M →ₗ[R] N} (h : ∀ i, f (P.vector i) = g (P.vector i)) :
    f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨r,rfl⟩ := P.onto x
  rw [Fintype.linearCombination_apply,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

theorem single [DecidableEq σ] (v : σ → N) (i : σ) :
    Fintype.linearCombination R v (Pi.single i 1) = v i := by
  rw [Fintype.linearCombination_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Pi.single_eq_same,one_smul]
  intro b _ hb
  rw [Pi.single_eq_of_ne hb,zero_smul]

theorem descend (b : (P.index → R) →ₗ[R] N) (hb : ∀ x : P.relations, b x.val = 0) :
    ∃ f : M →ₗ[R] N, ∀ x, f (P.form x) = b x := by
  let d : {g : (P.index → R) →ₗ[R] N // P.form.ker ≤ g.ker} :=
    ⟨b,fun x hx => hb ⟨x,hx⟩⟩
  let e := LinearMap.liftOfSurjective (f := P.form) (M₃ := N) P.onto
  exact ⟨e d,fun x => LinearMap.congr_fun (congrArg Subtype.val (e.symm_apply_apply d)) x⟩

end
end CharTwo.Canonical.Direct.Presentation
