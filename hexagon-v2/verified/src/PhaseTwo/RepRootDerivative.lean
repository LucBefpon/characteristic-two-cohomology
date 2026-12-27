import PhaseTwo.RepRootLift

/-!
# The derivative of the corrected root family
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h

local notation "Top" => secondRoot (αr)

variable {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {z : (R →ₐ[K] K) → G.lie} {dz : ι → G.lie}
    {j k : (R →ₐ[K] K) → K} {dj dk : ι → K}


theorem DAt.rootLow (hz : DAt v z dz) (hc : DAt v j dj) :
    DAt v (fun t => lowBlock g h (j t) (z t)) (fun i => dj i • Fₐ + Sh (dz i)) := by
  have hs := (hc.smul (DAt.const v Fₐ)).add (hz.lin Sh)
  simpa only [smul_zero,zero_add,lowBlock] using hs

theorem DAt.rootK (hz : DAt v z dz) (hb : DAt v k dk) (h₀ : z x = 0) :
    DAt v (fun t => rootCoeff g h (k t) (z t)) dk := by
  have he := ((hz.lin Sh).rsq.sub ((hz.rsq.lin (omitCoroot (αr))).lin Sh)).lin (readCoroot (αr))
  refine (hb.add he).congr (fun _ => rfl) (fun i => ?_)
  rw [h₀,map_zero,G.model.ad_symm 0,G.model.ad_symm 0,map_zero,map_zero,
    map_zero,map_zero,sub_self,map_zero,add_zero]

theorem DAt.rootD (hz : DAt v z dz) (hc : DAt v j dj) :
    ∃ de, DAt v (fun t => rootDenom g h (j t) (z t)) de := by
  have hm := ((hz.rootLow g h hc).lin (G.model.ad Eₐ)).rsq
  exact ⟨_,(DAt.const v (1 : K)).add ((hm.sub (DAt.const v Hₐ)).lin (readCoroot (αr)))⟩

omit [IsAlgClosed K] in
theorem DAt.square {e : (R →ₐ[K] K) → K} {de : ι → K} (he : DAt v e de) :
    DAt v (fun t => (e t)^2) (fun _ => 0) := by
  refine (he.smul he).congr (fun t => (sq _).symm) (fun i => ?_)
  rw [smul_eq_mul,smul_eq_mul,mul_comm,twice K]

theorem DAt.rootLift (hz : DAt v z dz) (hc : DAt v j dj) (hb : DAt v k dk)
    (h₀ : z x = 0) (hc₀ : j x = 1) (hb₀ : k x = 0) :
    DAt v (fun t => correctedRoot g h (j t) (k t) (z t))
      (fun i => (dj i • Fₐ + Sh (dz i)) + dk i • Eₐ) := by
  have hm := hz.rootLow g h hc
  have hk := hz.rootK g h hb h₀
  obtain ⟨de,he⟩ := hz.rootD g h hc
  have hh := (he.square.smul hm).add ((he.smul hk).smul (hm.lin Top))
  refine hh.congr (fun _ => rfl) (fun i => ?_)
  rw [h₀,hb₀,hc₀,rootDenom_zero,rootCoeff_zero,one_pow,one_smul,
    zero_smul,add_zero,smul_zero,zero_smul,zero_add,one_smul,smul_zero,add_zero,
    low_origin,secondRoot_F g]


omit [CharP K 2] [IsAlgClosed K] in
theorem Reg.noDirections {V : Type} [AddCommGroup V] [Module K V]
    {z : (R →ₐ[K] K) → V} (hz : Reg z) (x : R →ₐ[K] K) :
    DAt (Empty.elim : Empty → tangentSpace x) z Empty.elim := by
  intro l
  obtain ⟨r,hr⟩ := hz l
  exact ⟨r,hr,fun i => i.elim⟩

theorem Reg.rootEq (hz : Reg z) (hc : Reg j) (hb : Reg k) (w : G.lie) :
    Reg (fun t => correctedEq g h (j t) (k t) (z t) w) := by
  by_cases hn : Nonempty (R →ₐ[K] K)
  · obtain ⟨x⟩ := hn
    have hv := hz.noDirections x
    obtain ⟨de,hd⟩ := hv.rootD g h (hc.noDirections x)
    have he := ((hv.lin Sh).rsq.sub ((hv.rsq.lin (omitCoroot (αr))).lin Sh)).lin
      (readCoroot (αr))
    have hk := (hb.noDirections x).add he
    have h₁ := hd.square.square.reg.smul (Reg.const (Sh w))
    have h₂ := (hd.square.smul (hd.smul hk)).reg.smul (Reg.const (Top (Sh w)))
    exact h₁.add h₂
  exact fun _ => ⟨0,fun t => (hn ⟨t⟩).elim⟩

end PhaseTwo.Rep
