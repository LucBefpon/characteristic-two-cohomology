import PhaseTwo.ManuscriptIntervalPullback

/-! # Corollary 9.4. A common étale neighbourhood for an ambient scheme and its closure -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open CharTwo CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.Chart
open PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {K A B S T U V : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {r : U →ₐ[K] V}
    {f : A →ₐ[K] U} {g : B →ₐ[K] V} {j : S →ₐ[K] U} {k : T →ₐ[K] V}
    {x : B →ₐ[K] K} {y : T →ₐ[K] K} {v : V →ₐ[K] K}

/-- Restriction to an open by changes of coordinates and successive principal opens. -/
inductive BasicOpen (K : Type) [Field K] :
    {S U : Type} → [CommRing S] → [Algebra K S] → [CommRing U] → [Algebra K U] →
    (S →ₐ[K] U) → Prop where
  | equiv {S U : Type} [CommRing S] [Algebra K S] [CommRing U] [Algebra K U]
      (e : S ≃ₐ[K] U) : BasicOpen K e.toAlgHom
  | away {S : Type} [CommRing S] [Algebra K S] (d : S) : BasicOpen K (loc K d)
  | comp {S U W : Type} [CommRing S] [Algebra K S] [CommRing U] [Algebra K U]
      [CommRing W] [Algebra K W] {a : S →ₐ[K] U} {b : U →ₐ[K] W} :
      BasicOpen K b → BasicOpen K a → BasicOpen K (b.comp a)

theorem BasicOpen.jet (h : BasicOpen K j) (u : U →ₐ[K] K) : JetAt j u := by
  induction h with
  | equiv e => exact JetAt.of_equiv e _
  | away d => exact loc_jet _
  | comp _ _ ih ih' => exact (ih _).comp (ih' _)

/-- The two pullbacks have *the same* open piece of the closure as their source.
Here `p` cuts out the given closure and `q` cuts out the product on the model side. -/
def Diagram (p : A →ₐ[K] B) (q : S →ₐ[K] T) (x : B →ₐ[K] K) (y : T →ₐ[K] K) : Prop :=
  Function.Surjective p ∧ Function.Surjective q ∧
  ∃ (U V : Type) (_ : CommRing U) (_ : Algebra K U) (_ : CommRing V) (_ : Algebra K V)
    (j : S →ₐ[K] U) (k : T →ₐ[K] V) (r : U →ₐ[K] V)
    (f : A →ₐ[K] U) (g : B →ₐ[K] V) (v : V →ₐ[K] K),
    BasicOpen K j ∧ BasicOpen K k ∧ Cartesian j q k r ∧
    Certificate f ∧ Certificate g ∧ Cartesian f p g r ∧ v.comp g = x ∧ v.comp k = y

theorem diagram [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K U] [Algebra.FiniteType K V]
    (hp : Function.Surjective p) (hq : Function.Surjective q) (hr : Function.Surjective r)
    (hj : BasicOpen K j) (hk : BasicOpen K k)
    (he : g.comp p = r.comp f) (hm : k.comp q = r.comp j)
    (hf : JetAt f (v.comp r)) (hg : JetAt g v) (hx : v.comp g = x) (hy : v.comp k = y) :
    Diagram p q x y := by
  obtain ⟨a,ha,ha'⟩ := denominator hp he hf hg
  obtain ⟨b,hb,hb'⟩ := denominator hq hm (hj.jet (v.comp r)) (hk.jet v)
  obtain ⟨c,hc,hc'⟩ := jet_iff.mp hf
  let s := a*b*c
  have hs : IsUnit (v (r s)) := by
    change IsUnit ((v.comp r) (a*b*c))
    rw [map_mul,map_mul,hc,AlgHom.comp_apply,ha,AlgHom.comp_apply,hb,one_mul,one_mul]
    exact isUnit_one
  have hu := loc_unit K s
  change IsUnit (loc K s (a*b*c)) at hu
  rw [map_mul,map_mul,IsUnit.mul_iff,IsUnit.mul_iff] at hu
  have hf' := certificate_shrink hc' hu.2
  have sq := pullback hp hr he ha' hu.1.1
  let := loc_type K (r s)
  have hg' := Lifts.certificate (pullback_lifts hf' sq)
  let w := awayLiftAlgHom v hs
  have hw : w.comp (loc K (r s)) = v := loc_eval _
  exact ⟨hp,hq,_,_,_,_,_,_,_,_,_,_,_,w,
    .comp (.away s) hj,.comp (.away (r s)) hk,pullback hq hr hm hb' hu.1.2,
    hf',hg',sq,by rw [← AlgHom.comp_assoc,hw,hx],by rw [← AlgHom.comp_assoc,hw,hy]⟩

end
end PhaseTwo.ManuscriptInterval
