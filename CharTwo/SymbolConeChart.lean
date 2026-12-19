import CharTwo.SymbolConePoints

/-!
# Closed cones avoiding a hyperplane

If the intersection with the hyperplane is supported at the
origin, then every linear coordinate has a power divisible by the
hyperplane equation modulo the ideal of the cone.
-/
namespace CharTwo.Projective
noncomputable section
set_option autoImplicit false

variable {K V W R : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [CommRing R] [Algebra K R] {D : Set V}

theorem pol_induction {P : pol K V → Prop} (f : pol K V)
    (lin : ∀ e : V →ₗ[K] K, P (coord e)) (const : ∀ c, P (algebraMap K (pol K V) c))
    (add : ∀ f g, P f → P g → P (f+g)) (mul : ∀ f g, P f → P g → P (f*g)) : P f := by
  obtain ⟨f,hf⟩ := f
  change f ∈ Algebra.adjoin K _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨e,rfl⟩ := h
    exact lin e
  | algebraMap c => exact const c
  | add _ _ _ _ hf hg => exact add _ _ hf hg
  | mul _ _ _ _ hf hg => exact mul _ _ hf hg

def coords : (V →ₗ[K] K) →ₗ[K] pol K V where
  toFun := coord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Closed.preimage (h : Closed K D) (u : W →ₗ[K] V) : Closed K (u ⁻¹' D) := by
  intro x hx
  apply h
  intro f hf
  have hp : (fun y => f.val (u y)) ∈ pol K W := by
    clear hf
    induction f using pol_induction with
    | lin e => exact (coord (e.comp u)).property
    | const c => exact (pol K W).algebraMap_mem c
    | add _ _ ha hb => exact (pol K W).add_mem ha hb
    | mul _ _ ha hb => exact (pol K W).mul_mem ha hb
  exact hx ⟨_,hp⟩ (mem_vanish.mpr fun y hy => mem_vanish.mp hf _ hy)

theorem image_mem (p : pol K V →ₐ[K] R) (S : Subalgebra K R)
    (hs : ∀ e : V →ₗ[K] K, p (coord e) ∈ S) (f : pol K V) : p f ∈ S := by
  induction f using pol_induction with
  | lin e => exact hs e
  | const c => rw [AlgHom.commutes]; exact S.algebraMap_mem _
  | add _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul _ _ ha hb => rw [map_mul]; exact S.mul_mem ha hb

variable [Module.Finite K V]

theorem character (p : pol K V →ₐ[K] K) : ∃ x : V, ∀ f, p f = f.val x := by
  obtain ⟨x,hx⟩ := (Module.evalEquiv K V).surjective (p.toLinearMap.comp coords)
  refine ⟨x,fun f => ?_⟩
  induction f using pol_induction with
  | lin e => exact (LinearMap.congr_fun hx e).symm
  | const c => exact p.commutes c
  | add _ _ ha hb => rw [map_add,ha,hb];rfl
  | mul _ _ ha hb => rw [map_mul,ha,hb];rfl

theorem Closed.chart_power [IsAlgClosed K] (h : Closed K D) {e : V →ₗ[K] K}
    (he : ∀ x ∈ D, e x = 0 → x = 0) (u : V →ₗ[K] K) :
    ∃ (n : ℕ) (g : pol K V), coord u ^ n - coord e * g ∈ vanish K D := by
  let := pol_finite (K := K) (V := V)
  let I := Ideal.span ({coord e} : Set (pol K V)) ⊔ vanish K D
  have hm : coord u ∈ I.radical := by
    apply (Vertex.vanishes_iff_radical K I _).mp
    intro p hp
    obtain ⟨x,hx⟩ := character p
    have hd : x ∈ D := h fun f hf =>
      (hx f).symm.trans (hp (le_sup_right (a := Ideal.span {coord e}) hf))
    have hz : e x = 0 := (hx (coord e)).symm.trans (hp
      (le_sup_left (b := vanish K D) (Ideal.subset_span (Set.mem_singleton _))))
    exact (hx (coord u)).trans ((congrArg u (he x hd hz)).trans (map_zero u))
  obtain ⟨n,hn⟩ := hm
  obtain ⟨a,ha,b,hb,heq⟩ := Submodule.mem_sup.mp hn
  obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp ha
  exact ⟨n,g,by rw [← heq,add_sub_cancel_left];exact hb⟩

end
end CharTwo.Projective
