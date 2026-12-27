import QuotAtlasOpenMap
import Char2AtlasSheafOperator

/-! Agreement on coordinates forces intertwining along the actual
open immersion, including on arbitrary restricted sections. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K R B S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S]

theorem frobenius_pull [IsDomain S] (k : B →ₐ[K] S) (hk : Function.Injective k)
    (m : R →ₐ[K] B) {u : B →+ B} {v : S →+ S} (hu : FLinear 1 u) (hv : FLinear 1 v)
    (h : ∀ r, k (u (m r)) = v (k (m r))) (s : B) {b a : R} (hb : k (m b) ≠ 0)
    (hs : k s * k (m b) = k (m a)) : k (u s) = v (k s) := by
  have eq : m b ^ (2^1) * s = m (b*a) := by
    have e : s * m b = m a := hk (by rw [map_mul,hs])
    change m b ^ 2 * s = m (b*a)
    rw [map_mul,←e,pow_two,mul_assoc,mul_comm (m b) s]
  apply mul_left_cancel₀ hb
  calc
    k (m b) * k (u s) = k (u (m (b*a))) := by rw [←map_mul,←hu,eq]
    _ = v (k (m (b*a))) := h _
    _ = k (m b) * v (k s) := by rw [←eq,map_mul,map_pow,hv]

variable {E Q Y ι : Type} [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q] [IsDomain R]
    [TopologicalSpace Y] {U : Set R} {P : GivenSheaf K E Y}
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T) (F : RingedMap P.stalks (openRings K Q U))
    {O : Opens Y} {e : R →ₐ[K] P.obj O} {C : R →+ R}
    {σ : Operator (openRings K Q U) 1} {ψ : P.FMap}

def PullsOperator (a : P.Cover T) (F : RingedMap P.stalks (openRings K Q U))
    (ψ : P.FMap) (σ : Operator (openRings K Q U) 1) : Prop :=
  ∀ (V : Opens Y) (s : P.obj V),
    F.app V (a.equiv V (ψ.app V s)) = σ.app _ (F.app V (a.equiv V s))

theorem pulls_inside (hs : StalkIso F) (ho : (O : Set Y) ⊆ Set.range F.pt)
    (he : ∀ r, F.app O (a.equiv O (e r)) = restrict le_top (openCoord K Q U r))
    (hσ : ∀ r, σ.app ⊤ (openCoord K Q U r) = openCoord K Q U (C r))
    (hψ : ∀ r, ψ.app O (e r) = e (C r)) (V : Opens Y) (i : V ≤ O) (s : P.obj V) :
    F.app V (a.equiv V (ψ.app V s)) = σ.app _ (F.app V (a.equiv V s)) := by
  let W := preimage F.cont V
  let k : P.obj V →ₐ[K] Sec (openRings K Q U) W := (F.app V).comp (a.equiv V).toAlgHom
  let m := (P.res i).comp e
  have hk : Function.Injective k :=
    (interior_injective hs (V := V) (fun _ h => ho (i h))).comp (a.equiv V).injective
  have hm (r : R) : k (m r) = restrict le_top (openCoord K Q U r) := by
    change F.app V (a.equiv V (P.res i (e r))) = _
    rw [a.natural,←F.natural,he]
    rfl
  have hc (r : R) : k (ψ.app V (m r)) = σ.app W (k (m r)) := by
    have ht : ψ.app V (m r) = m (C r) := (ψ.natural i (e r)).symm.trans (congrArg (P.res i) (hψ r))
    rw [ht,hm,hm,←σ.natural,hσ]
  apply sec_ext
  intro x
  let := (zariski U).isOpenEmbedding'.preirreducibleSpace
  let := sections_domain (openRings K Q U) (W := W) ⟨x.val,x.property⟩
  obtain ⟨b,t,hb,ht⟩ := (Base.mem_iff K x.val.val _).mp (sec_mem (k s) x)
  have hn : k (m b) ≠ 0 := by
    intro hz
    rw [hm] at hz
    have h : algebraMap R Q b = 0 := congrArg (fun u : Sec (openRings K Q U) W => u.val x) hz
    exact hb (IsFractionRing.to_map_eq_zero_iff.mp h ▸ x.val.val.asIdeal.zero_mem)
  have ht' : k s * k (m b) = k (m t) := by
    rw [hm,hm]
    apply sec_ext
    intro y
    change (k s).val y * algebraMap R Q b = algebraMap R Q t
    rw [constant_field (k s) y x]
    exact ht
  exact congrArg (fun u : Sec (openRings K Q U) W => u.val x)
    (frobenius_pull k hk m (ψ.linear V) (σ.linear W) hc s hn ht')

theorem pulls_iff (hs : StalkIso F) (ho : (O : Set Y) = Set.range F.pt)
    (he : ∀ r, F.app O (a.equiv O (e r)) = restrict le_top (openCoord K Q U r))
    (hσ : ∀ r, σ.app ⊤ (openCoord K Q U r) = openCoord K Q U (C r)) :
    PullsOperator a F ψ σ ↔ ∀ r, ψ.app O (e r) = e (C r) := by
  constructor
  · intro h r
    apply (a.equiv O).injective
    apply interior_injective hs ho.subset
    rw [h,he,he,←σ.natural,hσ]
  intro h V s
  let i : V ⊓ O ≤ V := inf_le_left
  have eq := pulls_inside a F hs ho.subset he hσ h (V ⊓ O) inf_le_right (P.res i s)
  rw [←ψ.natural,a.natural,a.natural,←F.natural,←F.natural,←σ.natural] at eq
  refine sec_ext fun x => ?_
  have hx : F.pt x.val ∈ O := ho.symm.subset ⟨x.val,rfl⟩
  exact congrArg (fun u : Sec (openRings K Q U) (preimage F.cont (V ⊓ O)) =>
    u.val ⟨x.val,x.property,hx⟩) eq

#print axioms frobenius_pull
#print axioms pulls_iff

end
end QuotAtlas
