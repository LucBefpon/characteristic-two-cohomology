import PhaseTwo.RepJetInverse

/-!
# Vector-valued regular families with prescribed directional derivatives
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}

/-- Every scalar component is represented in the given coordinate ring. -/
def Reg (f : (R →ₐ[K] K) → V) : Prop :=
  ∀ l : V →ₗ[K] K, ∃ a : R, ∀ z : R →ₐ[K] K, z a = l (f z)

/-- The representing functions have prescribed derivatives at the indicated point. -/
def DAt {ι : Type} {x : R →ₐ[K] K} (v : ι → tangentSpace x)
    (f : (R →ₐ[K] K) → V) (df : ι → V) : Prop :=
  ∀ l : V →ₗ[K] K, ∃ a : R, (∀ z : R →ₐ[K] K, z a = l (f z)) ∧
    ∀ i, (v i).val a = l (df i)

theorem DAt.reg (h : DAt v f df) : Reg f := by
  intro l
  obtain ⟨a,ha,_⟩ := h l
  exact ⟨a,ha⟩

theorem tangent_one (d : tangentSpace x) : d.val 1 = 0 := by
  have h := d.property 1 1
  rwa [one_mul,map_one x,one_mul,eq_comm,add_eq_left] at h

theorem tangent_scalar (d : tangentSpace x) (k : K) : d.val (algebraMap K R k) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,tangent_one,smul_zero]

theorem DAt.const (v : ι → tangentSpace x) (y : V) :
    DAt v (fun _ => y) (fun _ => 0) := by
  intro l
  exact ⟨algebraMap K R (l y),fun z => (z.commutes _).trans (Algebra.algebraMap_self_apply _),
    fun i => (tangent_scalar (v i) _).trans (map_zero l).symm⟩

theorem DAt.eval (v : ι → tangentSpace x) (a : R) :
    DAt v (fun z => z a) (fun i => (v i).val a) := by
  intro l
  have he (k : K) : l k = l 1 * k := by
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  refine ⟨l 1 • a,fun z => ?_,fun i => ?_⟩
  · rw [map_smul,smul_eq_mul,he (z a)]
  rw [map_smul,smul_eq_mul,he ((v i).val a)]

theorem DAt.add (h : DAt v f df) (k : DAt v g dg) :
    DAt v (fun z => f z + g z) (fun i => df i + dg i) := by
  intro l
  obtain ⟨a,ha,ha'⟩ := h l
  obtain ⟨b,hb,hb'⟩ := k l
  refine ⟨a+b,fun z => ?_,fun i => ?_⟩
  · rw [map_add,ha,hb,map_add]
  rw [map_add,ha',hb',map_add]

theorem DAt.sub (h : DAt v f df) (k : DAt v g dg) :
    DAt v (fun z => f z - g z) (fun i => df i - dg i) := by
  intro l
  obtain ⟨a,ha,ha'⟩ := h l
  obtain ⟨b,hb,hb'⟩ := k l
  refine ⟨a-b,fun z => ?_,fun i => ?_⟩
  · rw [map_sub,ha,hb,map_sub]
  rw [map_sub,ha',hb',map_sub]

theorem DAt.lin (h : DAt v f df) (L : V →ₗ[K] W) :
    DAt v (fun z => L (f z)) (fun i => L (df i)) :=
  fun l => h (l.comp L)

theorem DAt.smul {c : (R →ₐ[K] K) → K} {dc : ι → K} (hc : DAt v c dc) (h : DAt v f df) :
    DAt v (fun z => c z • f z) (fun i => c x • df i + dc i • f x) := by
  intro l
  obtain ⟨a,ha,ha'⟩ := hc LinearMap.id
  obtain ⟨b,hb,hb'⟩ := h l
  refine ⟨a*b,fun z => ?_,fun i => ?_⟩
  · rw [map_mul,ha,hb,LinearMap.id_apply,map_smul,smul_eq_mul]
  rw [(v i).property,ha,hb,ha',hb',LinearMap.id_apply,LinearMap.id_apply,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (l (f x))]

theorem DAt.sum {α : Type} (s : Finset α) {p : α → (R →ₐ[K] K) → V} {q : α → ι → V}
    (h : ∀ a ∈ s, DAt v (p a) (q a)) :
    DAt v (fun z => ∑ a ∈ s, p a z) (fun i => ∑ a ∈ s, q a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using DAt.const v (0 : V)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem DAt.congr (h : DAt v f df) (hf : ∀ z, f z = g z) (hd : ∀ i, df i = dg i) :
    DAt v g dg := by rwa [← funext hf,← funext hd]


end PhaseTwo.Rep
