import PhaseTwo.ManuscriptEmbeddingAll

/-!
# The canonical identities and common splitting pass to equivariant prime quotients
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

variable {q : R →ₐ[K] S} {V : S →+ S}

theorem push (hq : Function.Surjective q) (hk : ∀ x, q x = 0 → q (C x) = 0) :
    ∃ V : S →+ S, ∀ x, V (q x) = q (C x) := by
  choose l hl using (show ∀ y, ∃ x, q x = y from hq)
  let v (x : S) := q (C (l x))
  have he (x : R) : v (q x) = q (C x) := by
    have h := hk (l (q x) - x) (by rw [map_sub,hl,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at h
    exact h
  have ha (x y : S) : v (x+y) = v x + v y := by
    obtain ⟨x,rfl⟩ := hq x
    obtain ⟨y,rfl⟩ := hq y
    rw [←map_add,he,he,he,map_add,map_add]
  exact ⟨AddMonoidHom.mk' v ha,he⟩

theorem push_linear (hq : Function.Surjective q) (hv : ∀ x, V (q x) = q (C x))
    (h : FLinear 1 C) : FLinear 1 V := by
  intro x y
  obtain ⟨x,rfl⟩ := hq x
  obtain ⟨y,rfl⟩ := hq y
  rw [←map_pow,←map_mul,hv,h,map_mul,hv]

theorem push_common (he : X.Equivariant Y q) (hq : Function.Surjective q)
    (hv : ∀ x, V (q x) = q (C x)) (h : Common X C) : Common Y V := by
  refine ⟨push_linear hq hv h.linear,by simpa only [map_one,h.one] using hv 1,?_⟩
  intro I hi hs y hy
  obtain ⟨x,rfl⟩ := hq y
  rw [hv]
  refine h.stable (Ideal.comap q I) (hi.comap _) ?_ x hy
  intro g a ha
  change q (X.act g a) ∈ I
  rw [←he.on_act]
  exact hs _ _ ha

theorem push_canonical (he : X.Equivariant Y q) (hq : Function.Surjective q)
    (hv : ∀ x, V (q x) = q (C x)) (h : BCanonical d X C) : BCanonical d Y V := by
  refine ⟨push_linear hq hv h.linear,by simpa only [map_one,h.one] using hv 1,?_,?_⟩
  · intro t x
    obtain ⟨x,rfl⟩ := hq x
    rw [hv,he.on_act,he.on_act,h.torus,hv]
  intro a ha r
  obtain ⟨U,hu,hu'⟩ := h.root a ha r
  have hh (t : K) (x : R) :
      Y.act (r.plus.u t) (V (Y.act (r.plus.u t)⁻¹ (q x))) = V (q x) + q (U (t • x)) := by
    rw [he.on_act,hv,he.on_act,hu',map_add,hv]
  have hk (x : R) (hx : q x = 0) : q (U x) = 0 := by
    have h' := hh 1 x
    rw [hx,map_zero,map_zero,map_zero,one_smul,zero_add] at h'
    exact h'.symm
  obtain ⟨W,hw⟩ := push hq hk
  refine ⟨W,push_linear hq hw hu,fun t x => ?_⟩
  obtain ⟨x,rfl⟩ := hq x
  rw [hh,←map_smul,hw]

theorem push_split [IsDomain S] (he : X.Equivariant Y q) (hq : Function.Surjective q)
    (h : OnCharts d X C) :
    ∃ V : S →+ S, (∀ a, V (q a) = q (C a)) ∧ Common Y V ∧ BCanonical d Y V := by
  have hk (x : R) (hx : q x = 0) : q (C x) = 0 := by
    refine h.common.stable (RingHom.ker q.toRingHom) (RingHom.ker_isPrime _).isRadical ?_ x hx
    intro g a ha
    change q (X.act g a) = 0
    change q a = 0 at ha
    rw [←he.on_act,ha,map_zero]
  obtain ⟨V,hv⟩ := push hq hk
  exact ⟨V,hv,push_common he hq hv h.common,push_canonical he hq hv h.canonical⟩

end
end PhaseTwo.ManuscriptEmbedding
