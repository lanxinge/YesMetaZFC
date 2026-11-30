import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.KP.Sigma1Graph
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部语法标签的有限序数码

固定构造符的标签由空集和有限次后继唯一确定。这里只编码宿主给出的有限标签；
公式长度、变量编号和递归指标仍是模型自身 ω 的元素，不要求它们外部标准。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}}

def Num_d : Nat → M.Domain → Prop
  | 0, x => ∀ y, ¬ M.mem y x
  | n+1, x => ∃ y, Num_d n y ∧ M.SuccessorOf x y

def num_m : (k : Nat) → {n : Nat} → Term n → Formula 1 n
  | 0, _, x => Formula.isEmpty x
  | k+1, _, x => .existsE (.conj (num_m k .newest) (Formula.isSuccessor x.weaken .newest))

@[simp] theorem num_closed_l (k : Nat) {n} (x : Term n) (hx : x.freeSupport = []) :
    (num_m k x).FreeClosed := by
  induction k generalizing n with
  | zero => exact Formula.isEmpty_freeClosed x hx
  | succ k ih =>
    simp only [num_m, Definitional.Formula.FreeClosed]
    exact ⟨ih .newest rfl, Formula.isSuccessor_freeClosed _ _ (by simpa using hx) rfl⟩

theorem num_sat_l (k : Nat) {n} (ρ : Env M n) (x : Term n) :
    Formula.satisfies ρ (num_m k x) ↔ Num_d k (x.eval ρ) := by
  induction k generalizing n with
  | zero => exact Formula.satisfies_isEmpty_iff ρ x
  | succ k ih =>
    simp only [num_m, Num_d, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      ih, Formula.satisfies_isSuccessor_iff, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

theorem num_exists_l (hKP : M.Models KP) (k : Nat) : ∃ x : M.Domain, Num_d k x := by
  induction k with
  | zero => exact KP.exists_empty hKP
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := KP.exists_successor hKP x
    exact ⟨y, x, hx, hy⟩

theorem num_unique_l (hE : Extensional M) {k} {x y : M.Domain} (hx : Num_d k x) (hy : Num_d k y) : x = y := by
  induction k generalizing x y with
  | zero => exact hE.eq_of_same_members x y (fun a => ⟨fun h => (hx a h).elim, fun h => (hy a h).elim⟩)
  | succ k ih =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    have he := ih ha hb
    subst b
    exact hE.eq_of_same_members x y (fun a => (hxa a).trans (hyb a).symm)

theorem num_lt_l (hE : Extensional M) {k l x y} (hx : Num_d k x) (hy : Num_d l y)
    (h : k < l) : M.mem x y := by
  induction l generalizing y with
  | zero => omega
  | succ l ih =>
    obtain ⟨a, ha, hya⟩ := hy
    by_cases hk : k = l
    · subst k
      exact (num_unique_l hE ha hx) ▸ hya.predecessor_mem
    · exact (hya x).mpr (Or.inl (ih ha (by omega)))

theorem num_injective_l (hKP : M.Models KP) {k l} {x : M.Domain} (hk : Num_d k x) (hl : Num_d l x) : k = l := by
  apply Classical.byContradiction
  intro h
  have he : M.mem x x := by
    rcases Nat.lt_or_gt_of_ne h with h | h
    · exact num_lt_l hKP.1 hk hl h
    · exact num_lt_l hKP.1 hl hk h
  exact KP.mem_irrefl_d hKP x he

theorem num_mem_l (hE : Extensional M) {ω k x} (hω : M.IsOmega ω) (hx : Num_d k x) : M.mem x ω := by
  induction k generalizing x with
  | zero =>
    obtain ⟨e, he, heω⟩ := hω.1.1
    exact num_unique_l hE (k := 0) he hx ▸ heω
  | succ k ih =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨y, hya, hyω⟩ := hω.1.2 a (ih ha)
    have he := hE.eq_of_same_members y x (fun z => (hya z).trans (hxa z).symm)
    exact he ▸ hyω

end YesMetaZFC.SetTheory.Internal

/-! ## 地模型内的集合结构编码

结构码是有序对 (X,R)，其中 X 非空而 R⊆X×X。解码载体是实际子类型，关系
从模型内图逐点读取；不选择载体基点，也不假设解码结构满足外延性或 ZFC。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule sq_code := OrderedPairConvention.Interpretation.satisfies_code_iff
set_predicate_rule sq_rel := Formula.satisfies_isRelation_iff
set_predicate_rule sq_entry := Formula.satisfies_orderedPairMem_iff

set_predicate Smdl_d / smdl_m (c X R) in M using I :=
  ⟪sq_code(c, X, R) ∧ (∃ x, x ∈ X) ∧ sq_rel(R) ∧ ∀ x y, sq_entry(x, y, R) → x ∈ X ∧ y ∈ X⟫

/-- 编码结构的外部解码与地模型同层，不从非空性消去出 Type 数据。 -/
def smdl_structure_l {X R : M.Domain} (hX : ∃ x, M.mem x X) : Structure.{u} where
  Domain := {x : M.Domain // M.mem x X}
  nonempty := hX.elim (fun x hx => ⟨⟨x, hx⟩⟩)
  mem x y := M.PairMember I x.val y.val R

theorem smdl_unique_l {c X R Y S} (h : Smdl_d I c X R) (k : Smdl_d I c Y S) : X = Y ∧ R = S :=
  I.injective h.1 k.1

/-- 在非空集合上，任意实际二元公式都生成内部关系结构及精确解释证书。 -/
theorem smdl_exists_l (hZF : M.Models ZF) {n} (φ : BinarySchema n) (ρ : Env M n)
    {X} (hX : ∃ x, M.mem x X) : ∃ c R, Smdl_d I c X R ∧
      ∀ x y, M.PairMember I x y R ↔ M.mem x X ∧ M.mem y X ∧ φ.denote ρ x y := by
  obtain ⟨R, hR, hr⟩ := ZF.exists_setRelationOn_of_denote hZF I φ ρ X
  obtain ⟨c, hc⟩ := I.total X R
  exact ⟨c, R, ⟨hc, hX, hR⟩, hr⟩

/-- 任意非空模型内集合的诱导隶属结构，直接作为编码设施的实际实例。 -/
theorem smdl_membership_l (hZF : M.Models ZF) {X} (hX : ∃ x, M.mem x X) :
    ∃ c R, Smdl_d I c X R ∧ ∀ x y,
      M.PairMember I x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y := by
  let φ : BinarySchema 0 := { code := .mem 1 0 }
  simpa only [schema_eval, φ, Formula.satisfies_mem_iff,
    Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_zero_push] using
    smdl_exists_l I hZF φ ⟨Fin.elim0, fun _ => X⟩ hX

end YesMetaZFC.SetTheory.Internal

/-! ## 集合关系的规范商及下降映射

等价类由有界分离形成，全部类由有界函数图收集。泛性质直接构造唯一的内部函数图，
不选择代表元，也不引入对象层选择公理。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

structure Qt_equiv_d (A E : M.Domain) : Prop where
  refl : ∀ x, M.mem x A → Rd_entry_d x x E
  symm : ∀ x y, Rd_entry_d x y E → Rd_entry_d y x E
  trans : ∀ x y z, Rd_entry_d x y E → Rd_entry_d y z E → Rd_entry_d x z E

set_predicate_rule sq_rd_entry := rd_entry_sat_l

set_predicate Qt_class_d / qt_class_m (A E x B) in M :=
  ⟪∀ y, y ∈ B ↔ y ∈ A ∧ sq_rd_entry(x, y, E)⟫

structure Qt_map_d (A E q C : M.Domain) : Prop where
  function : Fn0_d A C q
  range : ∀ B, M.mem B C ↔ ∃ x, Rd_entry_d x B q
  classes : ∀ x B, Rd_entry_d x B q ↔ M.mem x A ∧ Qt_class_d A E x B

/-- 规范商只收集实际等价类。先以子集条件界定候选类，再在原载体上逐点检查。 -/
theorem qt_map_exists_kp_l (K : M.Models KP) (A E : M.Domain) : ∃ q C, Qt_map_d A E q C := by
  let I := kp_pair_l K
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => E),fun _ => A⟩
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .conj (Formula.subset .newest (.bound 2)) (Formula.forallMem (.bound 2)
      (.iff (.mem .newest (.bound 1)) (rd_entry0_m (.bound 2) .newest (.bound 4))))
    delta0 := deltaₛ .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))) }
  let ψ := S1_binary.of_delta0 φ
  have bounded x B : φ.toBinarySchema.denote ρ x B ↔
      M.MemberSubset B A ∧ ∀ y, M.mem y A → (M.mem y B ↔ Rd_entry_d x y E) := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,
      Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l K.1]
    rfl
  have sat x B : ψ.schema.denote ρ x B ↔ Qt_class_d A E x B :=
    (S1_binary.of_delta0_sat_l φ ρ x B).trans ((bounded x B).trans ⟨fun ⟨sub,read⟩ y =>
      ⟨fun hy => ⟨sub y hy,(read y (sub y hy)).mp hy⟩,fun ⟨hy,xy⟩ => (read y hy).mpr xy⟩,
      fun h => ⟨fun y hy => ((h y).mp hy).1,fun y hy => (h y).trans (and_iff_right hy)⟩⟩)
  have total x (_ : M.mem x A) : ∃ B, ψ.schema.denote ρ x B := by
    let θ : Delta0UnarySchema 2 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
    let η : Env M 2 := ⟨Fin.cases x (fun _ => E),fun _ => A⟩
    obtain ⟨B,read⟩ := KP.separation_exists_d K θ η A
    exact ⟨B,(sat x B).mpr fun y => (read y).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l K.1 ..)⟩
  have unique x B C (hb : Qt_class_d A E x B) (hc : Qt_class_d A E x C) : B = C :=
    K.1.eq_of_same_members B C fun y => (hb y).trans (hc y).symm
  obtain ⟨q,hq⟩ := KP.s1_graph_l K ψ ρ A total
    (fun x _ B C hB hC => unique x B C ((sat x B).mp hB) ((sat x C).mp hC))
  have read x B : Rd_entry_d x B q ↔ M.mem x A ∧ Qt_class_d A E x B := by
    constructor
    · rintro ⟨p,tag,pq⟩
      obtain ⟨y,hy,C,hc,tag'⟩ := (hq p).mp pq
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨hy,(sat _ _).mp hc⟩
    · rintro ⟨hx,hB⟩
      obtain ⟨p,tag⟩ := I.total x B
      exact ⟨p,tag,(hq p).mpr ⟨x,hx,B,(sat x B).mpr hB,tag⟩⟩
  obtain ⟨C,hC⟩ := rd_fun_exists_l K .range q q q
  have fn : M.IsSetFunctionFromTo I q A C := by
    refine ⟨⟨fun p hp => ?_,fun x b c xb xc => unique x b c ((read x b).mp xb).2 ((read x c).mp xc).2⟩,
      fun x => ⟨fun hx => (total x hx).imp fun b hb => (read x b).mpr ⟨hx,(sat x b).mp hb⟩,
        fun ⟨b,xb⟩ => ((read x b).mp xb).1⟩,?_⟩
    · obtain ⟨x,_,b,_,tag⟩ := (hq p).mp hp
      exact ⟨x,b,tag⟩
    · intro x hx
      obtain ⟨b,hb⟩ := total x hx
      have xb := (read x b).mpr ⟨hx,(sat x b).mp hb⟩
      exact ⟨b,(hC b).mpr ⟨x,xb⟩,xb⟩
  exact ⟨q,C,fn0_of_function_l K fn,hC,read⟩

theorem qt_map_exists_l (hZF : M.Models ZF) (A E : M.Domain) : ∃ q C, Qt_map_d A E q C :=
  qt_map_exists_kp_l (ZF.modelsKP hZF) A E

theorem Qt_map_d.kernel_l (hE : Extensional M) {A E q C x y B D : M.Domain}
    (h : Qt_map_d A E q C) (he : Qt_equiv_d A E) (hx : Rd_entry_d x B q) (hy : Rd_entry_d y D q) :
    B = D ↔ Rd_entry_d x y E := by
  obtain ⟨hxA, hB⟩ := (h.classes x B).mp hx
  obtain ⟨hyA, hD⟩ := (h.classes y D).mp hy
  refine ⟨fun e => ((hB y).mp (e.symm ▸ (hD y).mpr ⟨hyA, he.refl y hyA⟩)).2, fun hxy => ?_⟩
  apply hE.eq_of_same_members B D
  intro z
  exact (hB z).trans ((and_congr_right fun _ =>
    ⟨he.trans y x z (he.symm x y hxy), he.trans x y z hxy⟩).trans (hD z).symm)

/-- 任何在等价类上为常值的实际函数，都唯一地通过商映射分解。 -/
theorem qt_descend_l (hZF : M.Models ZF) {A q C Y f : M.Domain} (hq : Fn0_d A C q)
    (hr : ∀ B, M.mem B C → ∃ x, Rd_entry_d x B q) (hf : Fn0_d A Y f)
    (hc : ∀ x y B u v, Rd_entry_d x B q → Rd_entry_d y B q →
      Rd_entry_d x u f → Rd_entry_d y v f → u = v) :
    ∃ g, Fn0_d C Y g ∧ (∀ x B y, Rd_entry_d x B q → Rd_entry_d x y f → Rd_entry_d B y g) ∧
      ∀ k, Fn0_d C Y k → (∀ x B y, Rd_entry_d x B q → Rd_entry_d x y f → Rd_entry_d B y k) → k = g := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let ρ : Env M 2 := (⟨fun _ => q, fun _ => q⟩ : Env M 1).push f
  let φ : BinarySchema 2 := { code := closedₛ .existsE (.conj (rd_entry_m .newest (.bound 2) (.bound 4))
    (rd_entry_m .newest (.bound 1) (.bound 3))) }
  have sat B y : φ.denote ρ B y ↔ ∃ x, Rd_entry_d x B q ∧ Rd_entry_d x y f := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry_sat_l hZF.1]; rfl
  obtain ⟨g, hg, spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := C) (target := Y)
    (fun B hB => by
      obtain ⟨x, hx⟩ := hr B hB
      obtain ⟨y, _, hxy⟩ := hf.2.1 x (hq.bound_l hx).1
      exact ⟨y, (sat B y).mpr ⟨x, hx, hxy⟩⟩)
    (fun B _ u v hu hv => by
      obtain ⟨x, hx, hxu⟩ := (sat B u).mp hu
      obtain ⟨y, hy, hyv⟩ := (sat B v).mp hv
      exact hc x y B u v hx hy hxu hyv)
    (fun B y _ hy => ((sat B y).mp hy).elim fun _ hx => (hf.bound_l hx.2).2)
  have fn := fn0_of_function_l (ZF.modelsKP hZF) hg
  have law x B y (hx : Rd_entry_d x B q) (hy : Rd_entry_d x y f) : Rd_entry_d B y g :=
    (spec B y).mpr ⟨(hq.bound_l hx).2, (sat B y).mpr ⟨x, hx, hy⟩⟩
  refine ⟨g, fn, law, fun k hk hkq => hk.ext_l hZF.1 fn ?_⟩
  intro B hB
  obtain ⟨x, hx⟩ := hr B hB
  obtain ⟨y, _, hy⟩ := hf.2.1 x (hq.bound_l hx).1
  exact ⟨y, hkq x B y hx hy, law x B y hx hy⟩

end YesMetaZFC.SetTheory.Internal
