import EveCartierOrbit
import EveCartierBase

/-!
# Central projection intertwines the two actual marked operators

Compare in the original localization sheaves. The coordinate identity
from descent is transported via square denominators and the released
pullback of sections, without assuming a relation on fraction fields.
-/
noncomputable section
namespace EveCartier.Central
open TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge FrobBridge.Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen CharTwo.AffineGroup.Flag
open CharTwo.Vertex.FRegular PhaseTwo.ManuscriptEmbedding JointEight
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000

variable {K A B R S E Q : Type} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {d : F.Data}

private theorem pull_equation (Q : Type) [Field Q] [Algebra K Q] [Algebra S Q]
    [IsScalarTower K S Q] [IsFractionRing S Q] {U : Set R} {V : Set S} (φ : R →ₐ[K] S)
    (h : ∀ x : zariski V, PrimeSpectrum.comap φ.toRingHom x.val ∈ zariski U)
    (W : Opens (zariski U)) (s : (openSpec K (zariski U)).obj W)
    (x : preimage (openMap φ h).cont W) {a b : R}
    (hy : value K E W s ⟨(openMap φ h).pt x.val,x.property⟩ * algebraMap R E b = algebraMap R E a) :
    value K Q _ ((openMap φ h).pull W s) x * algebraMap S Q (φ b) = algebraMap S Q (φ a) := by
  have e := (openMap_gives E Q φ h).equation (openCompare K E W s) x.val x.property hy
  rw [openRinged_app] at e
  exact e

variable [CharP K 2]

private theorem marked_clear {red : G.Reductive} {L : G.Flag} {u : L.Data}
    {X : G.AlgebraAction R} {j : R →ₐ[K] B} {T : R →+ R} {J : Further X}
    (m : SourceAndTargets red u X j T J) (ht : FLinear 1 T)
    (W : Opens (zariski (charts j))) (s : (openSpec K (zariski (charts j))).obj W)
    (x : W) {a b : R} (h : value K E W s x * algebraMap R E (b^2) = algebraMap R E a) :
    value K E W (sectionsOf (marked m) W s) x * algebraMap R E b = algebraMap R E (T a) := by
  let := m.choose
  obtain ⟨D,he⟩ := PhaseTwo.ManuscriptEmbedding.extend (E := E) ht
  have e := marked_scalar m he (b := 1) (fun r => (one_smul K _).symm) W s x
  rw [map_one,one_mul] at e
  rw [← e,mul_comm,he.clear h]

private theorem pull_marked {red : G.Reductive} {red' : H.Reductive} {L : G.Flag} {u : L.Data}
    {X : G.AlgebraAction R} {Y : H.AlgebraAction S} {j : R →ₐ[K] B} {k : S →ₐ[K] A}
    {T : R →+ R} {V P : S →+ S} {J : Further X} {J' : Further Y} {N : Q →+ Q}
    (m : SourceAndTargets red u X j T J) (m' : SourceAndTargets red' d Y k V J')
    (ht : FLinear 1 T) (hv : FLinear 1 V) (φ : R →ₐ[K] S) (hi : Function.Injective φ)
    (h : ∀ x : zariski (charts k), PrimeSpectrum.comap φ.toRingHom x.val ∈ zariski (charts j))
    (hl : Jacobson.Scales P N) (hm : ∀ r y, P (φ r*y) = φ r*P y)
    (hc : ∀ r, P (V (φ r)) = φ (T r)) (W : Opens (zariski (charts j)))
    (s : (openSpec K (zariski (charts j))).obj W) :
    let f := openMap φ h
    onOpen hl (preimage f.cont W) (sectionsOf (marked m') _ (f.pull W s)) =
      f.pull W (sectionsOf (marked m) W s) := by
  let := m.choose
  let := m'.choose
  let E := FractionRing R
  let f := openMap φ h
  let O := preimage f.cont W
  apply (openCompare K Q (U := charts k) O).injective
  apply sec_ext
  intro x
  let z : W := ⟨f.pt x.val,x.property⟩
  obtain ⟨a,b,hb,hy⟩ := Jacobson.clear_square R (value K E W s z)
  have hu := pull_equation Q φ h W s x hy
  rw [map_pow φ] at hu
  have hu' := marked_clear m' hv O (f.pull W s) x hu
  have hd := pull_equation Q φ h W _ x (marked_clear m ht W s z hy)
  change value K Q O (onOpen hl O _) x = value K Q O (f.pull W (sectionsOf (marked m) W s)) x
  apply mul_right_cancel₀ ((map_ne_zero_iff (algebraMap S Q) (IsFractionRing.injective S Q)).mpr
    ((map_ne_zero_iff φ hi).mpr hb))
  rw [value_onOpen,mul_comm,← localize_mul hl (hm b),mul_comm,hu',hl.apply_map,hc]
  exact hd.symm

variable [IsAlgClosed K] {π : H.Hom G}
    (redH : H.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π)
    {u : (hπ.pushFlag redH redG F).Data}

theorem dense_descent (q : d.RootGroups) (p : u.RootGroups) :
    FLinear 1 (denseOperator redG u) ∧ FLinear 1 (denseOperator redH d) ∧
    ∀ x : Untwist K G.T, project (H.tateUntwist redH.smooth) redH hπ d
      (denseOperator redH d (Untwist.extend π.pullT x)) =
        Untwist.extend π.pullT (denseOperator redG u x) := by
  obtain ⟨C,v,z,f⟩ := frame_at redG p (dense_row redG p).choose
  obtain ⟨V,a,w,g⟩ := frame_at redH q (dense_row redH q).choose
  rw [dense_eq (red := redH) g,dense_eq (red := redG) f]
  exact ⟨section_linear f.dual.linear z,section_linear g.dual.linear w,descent redH redG hπ f g⟩

/-- Project the upstairs marked output on a pulled-back section.
The right hand side pulls back the actual downstairs marked output. -/
theorem marked_descent (q : d.RootGroups) (p : u.RootGroups) (hq : q.n^2 = 1) (hp : p.n^2 = 1)
    (W : Opens (zariski (charts (tateRoot redG hp))))
    (s : (openSpec K (zariski (charts (tateRoot redG hp)))).obj W) :
    letI := (denseSource redH q hq).choose
    let e := openMap (Untwist.extend π.pullT) (U := charts (tateRoot redG hp))
      (V := charts (tateRoot redH hq))
      (fun x => (open_preimage redH redG hπ q p hq hp x.val).mpr x.property)
    let h := (local_project redH hπ d (FractionRing (Untwist K H.T))).choose_spec
    onOpen h (preimage e.cont W) (sectionsOf (marked (denseSource redH q hq)) _ (e.pull W s)) =
      e.pull W (sectionsOf (marked (denseSource redG p hp)) W s) := by
  let := (denseSource redH q hq).choose
  have h := dense_descent redH redG hπ q p
  exact pull_marked (denseSource redG p hp) (denseSource redH q hq) h.1 h.2.1
    (Untwist.extend π.pullT) (pull_inj redH redG hπ)
    (fun x => (open_preimage redH redG hπ q p hq hp x.val).mpr x.property)
    (local_project redH hπ d (FractionRing (Untwist K H.T))).choose_spec
    (fun r => project_mul _ redH hπ d (by rw [← hπ.pullT_untwist_range redH redG]; exact ⟨r,rfl⟩))
    h.2.2 W s

#print axioms dense_descent
#print axioms marked_descent
end EveCartier.Central
end
