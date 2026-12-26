import YesMetaZFC.SetTheory.Descriptive.Coding.DecoderRules
import YesMetaZFC.SetTheory.Descriptive.Game.AnswerContinuity
import YesMetaZFC.SetTheory.Ord.Accumulation
open scoped YesMetaZFC.Tactic.Slim

/-! # 固定指数的实数任务

固定将要编码的行集 γ 以及 Moschovakis 表 H。第一类任务要求一份码
每行都有成功记录。第二类任务用已有的一轮 T 作初段界，要求某应答在
所有合格初段上都取得成功记录。两种任务都只读取此前各轮。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Kt_row_d / kt_row_m (H T c i) in M :=
  ⟪∃ y ∈ T, Mc_hit_d(H,c,i,y)⟫

set_predicate Kt_head_d / kt_head_m (H T c i) in M :=
  ⟪Kt_row_d(H,T,c,i) ∧ ∀ j ∈ i, Kt_row_d(H,T,c,j)⟫

variable (J : kpair_convention_l.Interpretation M) (b : Bool) in
set_predicate Kt_check_d / kt_check_m (ω B F E V L R γ H r T W) in M using J :=
  ⟪∀ c ∈ B, ∀ u ∈ B, Alt_map_d[b] (ω,B,F,E,V,L,R,r,c,u) →
    ∀ i ∈ γ, Kt_head_d(H,T,c,i) → Kt_row_d(H,W,u,i)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Kt_task_d / kt_task_m (ω B F E V L R γ H K z o P W x) in M using J :=
  ⟪Mc_addr_d(B,K,x,z,z,z,z,z) ∨
    (∃ c ∈ B, Mc_addr_d(B,K,x,z,o,c,z,z) ∧ ∀ i ∈ γ, Kt_row_d(H,W,c,i)) ∨
    (∃ r ∈ B, ∃ d ∈ B, ∃ T ∈ P, d ∈ T ∧
      ((Mc_addr_d(B,K,x,o,z,r,d,z) ∧ Kt_check_d[true] (ω,B,F,E,V,L,R,γ,H,r,T,W)) ∨
       (Mc_addr_d(B,K,x,o,o,r,d,z) ∧ Kt_check_d[false] (ω,B,F,E,V,L,R,γ,H,r,T,W))))⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Kt_add_d / kt_add_m (ω B F E V L R γ H K z o P x) in M using J :=
  ⟪∃ W, Formula.satisfies_isUnion_iff(W,P) ∧ Kt_task_d(ω,B,F,E,V,L,R,γ,H,K,z,o,P,W,x)⟫

structure Kt_run_d (J : kpair_convention_l.Interpretation M)
    (ω B F E V L R γ H K z o δ G U D : M.Domain) : Prop where
  base : Baire_d J ω B
  pair : Npair_d J ω K
  zero : M.mem z B
  one : M.mem o B
  diff : z ≠ o
  chain : Ac_chain_d B D δ G U
  step : ∀ P x, (∀ T, M.mem T P → M.MemberSubset T B) → M.mem x B →
    (Rd_entry_d P x D ↔ Kt_add_d J ω B F E V L R γ H K z o P x)

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 可用任意固定的解码表启动，因而选取停机序数在染色和应答之前。 -/
theoremₛ kt_run_l {ω B} (base : Baire_d I ω B) (F E V L R γ H : M.Domain) :
    ∃ K z o δ G U D, Kt_run_d I ω B F E V L R γ H K z o δ G U D := by
  obtain ⟨K,pair⟩ := npair_exists_l I Z base.1
  obtain ⟨z,o,hz,ho,diff⟩ := baire_distinct_l Z base
  letₛ W := ⟪B ∪ (𝒫((𝒫(B) as A)) as C)⟫
  obtainₛ D,rel,read := ⟪P, x ∈ W | Kt_add_d(ω,B,F,E,V,L,R,γ,H,K,z,o,P,x)⟫ using I
  obtain ⟨δ,G,U,chain⟩ := ac_chain_l Z B D
  refine ⟨K,z,o,δ,G,U,D,base,pair,hz,ho,diff,chain,fun P x hp hx => (read P x).trans ?_⟩
  exact ⟨fun h => h.2.2,fun h =>
    ⟨(hW P).mpr (Or.inr ((hC P).mpr fun T ht => (hA T).mpr (hp T ht))),(hW x).mpr (Or.inl hx),h⟩⟩

theoremₛ Kt_row_d.mono_l {H T W c i : M.Domain} (h : Kt_row_d H T c i) (sub : M.MemberSubset T W) :
    Kt_row_d H W c i := h.elim fun y hy => ⟨y,sub y hy.1,hy.2⟩

theoremₛ Kt_head_d.mono_l {H T W c i : M.Domain} (h : Kt_head_d H T c i) (sub : M.MemberSubset T W) :
    Kt_head_d H W c i := ⟨h.1.mono_l sub,fun j hj => (h.2 j hj).mono_l sub⟩

variable {ω B F E V L R γ H K z o δ G U D : M.Domain} (run : Kt_run_d I ω B F E V L R γ H K z o δ G U D)
include run

theoremₛ Kt_run_d.step_l {P i x} (past : Ac_past_d G i P) (hx : M.mem x B) :
    Rd_entry_d P x D ↔ Kt_add_d I ω B F E V L R γ H K z o P x :=
  run.step P x (fun T ht => ((past T).mp ht).elim fun _ h => run.chain.sub h.2) hx

theoremₛ Kt_run_d.final_l :
    ∃ P, Ac_past_d G δ P ∧ ∀ x, M.mem x B → Kt_task_d I ω B F E V L R γ H K z o P U x → M.mem x U := by
  obtain ⟨P,past,rule⟩ := run.chain.rule run.chain.top
  have un (x : M.Domain) : M.mem x U ↔ ∃ T, M.mem T P ∧ M.mem x T :=
    (Iff.intro (run.chain.stop x) (run.chain.extend_l run.chain.top)).trans past.before_l.symm
  exact ⟨P,past,fun x hx task => (rule x).mpr ⟨hx,Or.inr ((run.step_l Z past hx).mpr ⟨U,un,task⟩)⟩⟩

theoremₛ Kt_run_d.first_l {x} (hx : M.mem x U) :
    ∃ i P W, M.mem i δ ∧ Ac_past_d G i P ∧ (∀ y, M.mem y W ↔ Ac_before_d G i y) ∧
      Kt_task_d I ω B F E V L R γ H K z o P W x := by
  obtain ⟨i,hi,h⟩ := run.chain.first_l Z hx
  obtain ⟨P,past,add⟩ := run.chain.new_l h
  obtain ⟨W,un,task⟩ := (run.step_l Z past (run.chain.sub run.chain.top x hx)).mp add
  exact ⟨i,P,W,hi,past,fun y => (un y).trans past.before_l,task⟩

theoremₛ Kt_run_d.ne_l : ∃ i, M.mem i δ := by
  obtain ⟨x,hx,addr⟩ := mc_addr_l Z run.base run.pair run.zero run.zero run.zero run.zero run.zero
  obtain ⟨_,_,add⟩ := run.final_l Z
  obtain ⟨i,hi,_⟩ := run.chain.stop x (add x hx (Or.inl addr))
  exact ⟨i,hi⟩

theoremₛ Kt_run_d.collect_l {c} (hc : M.mem c B) (covered : ∀ i, M.mem i γ → Kt_row_d H U c i) :
    ∃ j W, M.mem j δ ∧ (∀ y, M.mem y W ↔ Ac_before_d G j y) ∧ ∀ i, M.mem i γ → Kt_row_d H W c i := by
  obtain ⟨x,hx,addr⟩ := mc_addr_l Z run.base run.pair run.zero run.one hc run.zero run.zero
  obtain ⟨_,_,add⟩ := run.final_l Z
  obtain ⟨i,P,W,hi,_,early,h⟩ := run.first_l Z (add x hx (Or.inr (Or.inl ⟨c,hc,addr,covered⟩)))
  rcases h with a | ⟨c',_,a,h⟩ | ⟨r,_,d,_,T,_,_,h⟩
  · exact (run.diff (a.injective_l Z run.base run.pair addr).2.1).elim
  · have eq := (addr.injective_l Z run.base run.pair a).2.2.1
    exact ⟨i,W,hi,early,eq.symm ▸ h⟩
  · rcases h with ⟨a,_⟩ | ⟨a,_⟩ <;> exact (run.diff (addr.injective_l Z run.base run.pair a).1).elim

/-- 截止 d 首次出现时的全部合格初段，能由同一更晚阶段严格界住应答。
首次接受任务时用的 T 可能更大，这只会增加该任务要通过的检查。 -/
theoremₛ Kt_run_d.bound_l (b : Bool) {r} (hr : M.mem r B)
    (legal : Kt_check_d I b ω B F E V L R γ H r U U)
    {a T} (ha : M.mem a δ) (at' : Rd_entry_d a T G) :
    ∃ j W, M.mem j δ ∧ M.mem a j ∧ (∀ y, M.mem y W ↔ Ac_before_d G j y) ∧
      Kt_check_d I b ω B F E V L R γ H r T W := by
  obtain ⟨d,hd,new⟩ := run.chain.fresh ha at'
  have db := run.chain.sub at' d hd
  have tag : M.mem (if b then z else o) B := by
    cases b
    · exact run.one
    · exact run.zero
  obtain ⟨x,hx,addr⟩ := mc_addr_l Z run.base run.pair run.one tag hr db run.zero
  obtain ⟨Q,past,add⟩ := run.final_l Z
  have check : Kt_check_d I b ω B F E V L R γ H r T U :=
    fun c hc u hu ans i hi h => legal c hc u hu ans i hi
      (h.mono_l (run.chain.mono_l at' run.chain.top ha))
  have done := add x hx (Or.inr (Or.inr ⟨r,hr,d,db,T,(past T).mpr ⟨a,ha,at'⟩,hd,by
    cases b
    · exact Or.inr ⟨addr,check⟩
    · exact Or.inl ⟨addr,check⟩⟩))
  obtain ⟨j,P,W,hj,prev,early,h⟩ := run.first_l Z done
  rcases h with ax | ⟨_,_,ax,_⟩ | ⟨r',_,d',_,S,hs,hd',op⟩
  · exact (run.diff (ax.injective_l Z run.base run.pair addr).1).elim
  · exact (run.diff (ax.injective_l Z run.base run.pair addr).1).elim
  have read : d = d' ∧ Kt_check_d I b ω B F E V L R γ H r S W := by
    rcases op with ⟨ax,h⟩ | ⟨ax,h⟩
    · obtain ⟨_,eq,rfl,rfl,_⟩ := addr.injective_l Z run.base run.pair ax
      cases b
      · exact (run.diff eq.symm).elim
      · exact ⟨rfl,h⟩
    · obtain ⟨_,eq,rfl,rfl,_⟩ := addr.injective_l Z run.base run.pair ax
      cases b
      · exact ⟨rfl,h⟩
      · exact (run.diff eq).elim
  obtain ⟨rfl,bound⟩ := read
  obtain ⟨k,kj,ks⟩ := (prev S).mp hs
  have le := run.chain.first_le_l Z ha (run.chain.ord.transitive _ hj _ kj) ⟨⟨T,at',hd⟩,new⟩ ks hd'
  have aj := le.elim (fun eq => eq.symm ▸ kj) fun ak => (run.chain.ord.mem hj).transitive _ kj _ ak
  have sub : M.MemberSubset T S := le.elim
    (fun eq => (run.chain.single (eq ▸ at' : Rd_entry_d k T G) ks) ▸ fun _ h => h)
    (run.chain.mono_l at' ks)
  exact ⟨j,W,hj,aj,early,fun c hc u hu ans i hi h => bound c hc u hu ans i hi (h.mono_l sub)⟩

end YesMetaZFC.SetTheory.Descriptive
