import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.KP.OrdinalCore
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs
import YesMetaZFC.Tactic.Witness.Standard
open scoped YesMetaZFC.Tactic.Slim

/-! # 读取全部早期阶段的累加递归

对 X 的子集逐轮添点。D 的一条边 (P,x) 表示早期各轮恰为 P 时
可加入 x。算子无需单调。停在首次没有新点的阶段，保留每轮的记录。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Ac_past_d / ac_past_m (G i P) in M :=
  ⟪∀ V, V ∈ P ↔ ∃ j ∈ i, Rd_entry_d(j,V,G)⟫

set_predicate Ac_before_d / ac_before_m (G i x) in M :=
  ⟪∃ j ∈ i, ∃ V, Rd_entry_d(j,V,G) ∧ x ∈ V⟫

set_predicate Ac_rule_d / ac_rule_m (X D P U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ X ∧ ((∃ V ∈ P, x ∈ V) ∨ Rd_entry_d(P,x,D))⟫

private set_predicate Ac_step_d / ac_step_m (X D F U) in M :=
  ⟪∃ P, (∀ V, V ∈ P ↔ ∃ j, Rd_entry_d(j,V,F)) ∧ Ac_rule_d(X,D,P,U)⟫

structure Ac_chain_d (X D α G U : M.Domain) : Prop where
  ord : M.IsOrdinal α
  top : Rd_entry_d α U G
  single : ∀ {i V W}, Rd_entry_d i V G → Rd_entry_d i W G → V = W
  total : ∀ i, M.mem i α → ∃ V, Rd_entry_d i V G
  sub : ∀ {i V}, Rd_entry_d i V G → M.MemberSubset V X
  rule : ∀ {i V}, Rd_entry_d i V G → ∃ P, Ac_past_d G i P ∧ Ac_rule_d X D P V
  fresh : ∀ {i V}, M.mem i α → Rd_entry_d i V G → ∃ x, M.mem x V ∧ ¬ Ac_before_d G i x
  stop : ∀ x, M.mem x U → Ac_before_d G α x

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ ac_chain_l (X D : M.Domain) : ∃ α G U, Ac_chain_d X D α G U := by
  obtainₛ B,pow := ⟪𝒫(X)⟫
  obtain ⟨κ,bound⟩ := ZF.exists_hartogsNumber Z I B
  let φ : BinarySchema 2 := {code := closedₛ ac_step_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := envₛ[X,D]
  have sat F V : φ.denote ρ F V ↔ Ac_step_d X D F V := readₛ ac_step_sat_l Z.1 ..
  obtain ⟨G,rec'⟩ := ZF.recursiveSequence_exists Z I ρ φ (by
    rintro F ⟨a,_,fn,dom⟩
    obtainₛ P,hp := ⟪ranₛ(F)⟫ via fn,dom
    obtainₛ U,hu := ⟪x ∈ X | (∃ V ∈ P, x ∈ V) ∨ Rd_entry_d(P,x,D)⟫
    refine ⟨U,(sat F U).mpr ⟨P,hp,hu⟩,?_⟩
    intro V hv
    obtain ⟨Q,hq,step⟩ := (sat F V).mp hv
    have eq := Z.1.eq_of_same_members P Q fun y => (hp y).trans (hq y).symm
    subst Q
    exact Z.1.eq_of_same_members V U fun x => (step x).trans (hu x).symm) bound.1
  have dom {i V} (iv : Rd_entry_d i V G) := (rec'.1.2.2 i).mpr ⟨V,iv⟩
  have rule {i V} (iv : Rd_entry_d i V G) : ∃ P, Ac_past_d G i P ∧ Ac_rule_d X D P V := by
    obtain ⟨H,res,h⟩ := rec'.2 i (dom iv) V iv
    obtain ⟨P,hp,step⟩ := (sat H V).mp h
    refine ⟨P,fun W => (hp W).trans ?_,step⟩
    exact ⟨fun ⟨j,jw⟩ => ⟨j,(res.2 j W).mp jw⟩,fun ⟨j,ji,jw⟩ => ⟨j,(res.2 j W).mpr ⟨ji,jw⟩⟩⟩
  have sub {i V} (iv : Rd_entry_d i V G) : M.MemberSubset V X :=
    (rule iv).elim fun _ h x hx => ((h.2 x).mp hx).1
  have fn : M.IsSetFunctionFromTo I G κ B :=
    ⟨rec'.1.2.1,rec'.1.2.2,fun i hi => ((rec'.1.2.2 i).mp hi).imp fun _ h => ⟨(pow _).mpr (sub h),h⟩⟩
  obtainₛ E,he := ⟪i ∈ κ | ∃ V, Rd_entry_d(i,V,G) ∧ ∀ x ∈ V, Ac_before_d(G,i,x)⟫
  have ne : ∃ i, M.mem i E := by
    apply Classical.byContradiction
    intro empty
    have no {i j V} (ij : M.mem i j) (iv : Rd_entry_d i V G) (jv : Rd_entry_d j V G) :=
      empty ⟨j,(he j).mpr ⟨dom jv,V,jv,fun x hx => ⟨i,ij,V,iv,hx⟩⟩⟩
    apply bound.not_cardinalLessOrEqual k
    refine ⟨G,fn,fun i j V iv jv => ?_⟩
    rcases bound.1.compare_eq_l Z.1 (dom iv) (dom jv) with eq | ij | ji
    · exact eq
    · exact (no ij iv jv).elim
    · exact (no ji jv iv).elim
  obtain ⟨α,hα,min⟩ := KP.mem_minimal_exists_d k ne
  obtain ⟨ak,U,au,stop⟩ := (he α).mp hα
  refine ⟨α,G,U,bound.1.mem ak,au,fun {i V W} => fn.1.2 i V W,
    fun i hi => (fn.2.1 i).mp (bound.1.transitive α ak i hi),sub,rule,?_,stop⟩
  intro i V hi iv
  apply Classical.byContradiction
  intro no
  exact min i ((he i).mpr ⟨dom iv,V,iv,fun x hx => Classical.byContradiction fun h => no ⟨x,hx,h⟩⟩) hi

set_predicate Ac_first_d / ac_first_m (G x i) in M :=
  ⟪(∃ V, Rd_entry_d(i,V,G) ∧ x ∈ V) ∧ ¬ Ac_before_d(G,i,x)⟫

variable {X D α G U : M.Domain} (chain : Ac_chain_d X D α G U)
include chain

theoremₛ Ac_chain_d.extend_l {i V x} (iv : Rd_entry_d i V G) (early : Ac_before_d G i x) : M.mem x V := by
  obtain ⟨P,past,rule⟩ := chain.rule iv
  obtain ⟨j,ji,W,jw,hx⟩ := early
  exact (rule x).mpr ⟨chain.sub jw x hx,Or.inl ⟨W,(past W).mpr ⟨j,ji,jw⟩,hx⟩⟩

theoremₛ Ac_chain_d.mono_l {i j V W} (iv : Rd_entry_d i V G) (jw : Rd_entry_d j W G)
    (ij : M.mem i j) : M.MemberSubset V W :=
  fun _ hx => chain.extend_l jw ⟨i,ij,V,iv,hx⟩

omit chain in
theoremₛ Ac_past_d.before_l {i P x} (past : Ac_past_d G i P) :
    (∃ V, M.mem V P ∧ M.mem x V) ↔ Ac_before_d G i x := by
  constructor
  · rintro ⟨V,hv,hx⟩
    obtain ⟨j,ji,jv⟩ := (past V).mp hv
    exact ⟨j,ji,V,jv,hx⟩
  · rintro ⟨j,ji,V,jv,hx⟩
    exact ⟨V,(past V).mpr ⟨j,ji,jv⟩,hx⟩

include Z in
theoremₛ Ac_chain_d.first_l {x} (hx : M.mem x U) : ∃ i, M.mem i α ∧ Ac_first_d G x i := by
  obtainₛ E,he := ⟪i ∈ α | ∃ V, Rd_entry_d(i,V,G) ∧ x ∈ V⟫
  obtain ⟨j,ja,V,jv,xv⟩ := chain.stop x hx
  obtain ⟨i,hi,min⟩ := KP.mem_minimal_exists_d k ⟨j,(he j).mpr ⟨ja,V,jv,xv⟩⟩
  obtain ⟨ia,h⟩ := (he i).mp hi
  exact ⟨i,ia,h,fun ⟨a,ai,b,ab,xb⟩ => min a ((he a).mpr ⟨chain.ord.transitive _ ia _ ai,b,ab,xb⟩) ai⟩

include Z in
theoremₛ Ac_chain_d.first_le_l {i j x V} (hi : M.mem i α) (hj : M.mem j α)
    (first : Ac_first_d G x i) (jv : Rd_entry_d j V G) (hx : M.mem x V) : i = j ∨ M.mem i j :=
  (chain.ord.compare_eq_l Z.1 hi hj).elim Or.inl fun h => h.elim Or.inr fun ji =>
    (first.2 ⟨j,ji,V,jv,hx⟩).elim

theoremₛ Ac_chain_d.new_l {x i} (first : Ac_first_d G x i) :
    ∃ P, Ac_past_d G i P ∧ Rd_entry_d P x D := by
  obtain ⟨⟨V,iv,xv⟩,notin⟩ := first
  obtain ⟨P,past,rule⟩ := chain.rule iv
  exact ⟨P,past,((rule x).mp xv).2.resolve_left fun h => notin ((past.before_l).mp h)⟩

end YesMetaZFC.SetTheory
