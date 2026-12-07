import YesMetaZFC.SetTheory.LargeCardinal.Demand.Setup
import YesMetaZFC.SetTheory.LargeCardinal.Demand.HistoryConstruction
import YesMetaZFC.SetTheory.LargeCardinal.Game.CatalogRead
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.LargeCardinal.Demand.ControlRecord
import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # 合法 demanding 请求的实际 24 槽载荷

载荷保存原辅助走法的 E 表行，并由同一 P 表取出源前缀程序。
B、U、E 始终来自弹性行；查询表的双池不被混入这些坐标。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- ℓ,k,κ,u,d,q,n,m,B,U,E,g₀,g₁,g₂,g₃,b,z,σ₀,…,σ₆。
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Td_issue_payload_d / td_issue_payload_m (ω δ E P a v:24) in M using I :=
  ⟪Td_move_d(a, v[0] , v[1] , v[2] , v[3]) ∧ v[1] ∈ ω ∧ v[2] ∈ δ ∧ Td_arity_d(v[1] , v[4] , v[5] , v[6] , v[7]) ∧
    v[4] ∈ ω ∧ v[5] ∈ ω ∧ v[6] ∈ ω ∧ v[7] ∈ ω ∧ Formula.satisfies_isLimitOrdinal_iff(v[2]) ∧
    tg_ee_data_sat_l(E, v[2] , v[5] , v[8] , v[9] , v[10] , v[11] , v[12] , v[13] , v[14]) ∧ Tg_program_data_d(P, v[5] , v[15] , v[16] , selectₛ(v, fun (i : Fin 7) => Fin.natAdd 17 i))⟫

end

@[simp] theorem td_issue_payload_closed_l {d} (ω δ E P a : Term d) (v : Fin 24 → Term d)
    (hw : ω.freeSupport = []) (hd : δ.freeSupport = []) (hE : E.freeSupport = [])
    (hP : P.freeSupport = []) (ha : a.freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) :
    (td_issue_payload_m ω δ E P a v).FreeClosed := by
  simp -implicitDefEqProofs [hw, hd, hE, hP, ha, hv]

/-- 同一原辅助走法给出弹性行，实际有限 q 在原程序表中取出全部七槽。 -/
theorem Td_setup_d.issue_payload_l (hZFC : M.Models ZFC) {p : Tg_params_d M.Domain}
    {X n h a : M.Domain} (setup : Td_setup_d hZFC p X)
    (aux : Td_aux_d (ZFC.models_zf_l hZFC) p n h a) :
    ∃ v : Fin 24 → M.Domain, Td_issue_payload_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
      p.ω p.δ p.E p.P a v := by
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨ℓ,k,κ,u,d,q,N,m,_,_,_,_,_,_,_,_,_,_,_,B,U,E,g₀,g₁,g₂,g₃,
    move,hk,hκ,arity,_,_,request,_,_,data,_⟩ := aux
  obtain_dep ⟨d₀,q₀,N₀,m₀,arity₀,hd,hq,hN,hm⟩ := td_arity_exists_l hZF setup.omega hk
  obtain_dep ⟨ed,eq,en,em⟩ := arity₀.unique_l hZF arity
  subst d₀ q₀ N₀ m₀
  obtain_dep ⟨H,_,table,_⟩ := setup.programs
  obtain_dep ⟨b,z,σ,_,program,_⟩ := table.get_l hZFC hq
  let v : Fin 24 → M.Domain := fun i =>
    [ℓ,k,κ,u,d,q,N,m,B,U,E,g₀,g₁,g₂,g₃,b,z,σ 0,σ 1,σ 2,σ 3,σ 4,σ 5,σ 6].get i
  refine_pack ⟨v,move,hk,hκ,arity,hd,hq,hN,hm,request.1,data,?_⟩
  refine Eq.mp ?_ program
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))) i

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Td_issue_result_d / td_issue_result_m (ω δ E P a) in M using I :=
  ⟪∃ v : 24, td_issue_payload_sat_l(ω, δ, E, P, a, v)⟫

end

section
variable (hZF : M.Models ZF)
local_alias "hKP" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l hKP

set_predicate Td_issue_control_fields_d / td_issue_control_fields_m (p:12 ) in M using hZF, hZF.1, hKP, I :=
  ⟪∀ n h a, td_aux_fields_sat_l(p,n,h,a) → Td_issue_result_d(p[0] ,p[5] ,p[9] ,p[10] ,a)⟫

end

noncomputable def td_issue_control_m {d} (p : Tg_params_d (Term d)) : Formula 1 d :=
  td_issue_control_fields_m p.values_l

@[simp] theorem td_issue_control_closed_l {d} (p : Tg_params_d (Term d)) (hp : p.closed_l) :
    (td_issue_control_m p).FreeClosed := by
  exact td_issue_control_fields_m_freeClosed _ (p.values_closed_l hp)

theorem Td_setup_d.issue_control_l (hZFC : M.Models ZFC) {d} (ρ : Env M d)
    (p : Tg_params_d (Term d)) {X : M.Domain}
    (setup : Td_setup_d hZFC (p.map_l (fun t => t.eval ρ)) X) :
    Formula.satisfies ρ (td_issue_control_m p) := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  simp only [td_issue_control_m, td_issue_control_fields_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    td_aux_fields_sat_l hZF,td_issue_result_sat_l I hZF.1,Definitional.Term.eval_weaken]
  intro n h a aux
  exact setup.issue_payload_l hZFC aux

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 已落下的原 demanding 请求及其真实程序载荷

前十九槽是同一控制记录，其后三槽为轮号、历史、原走法；再接二十四槽
实际 payload，末槽为当前时刻。原前缀及全部 Td_aux 规则一起保留。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

noncomputable def td_issued_payload_d {α : Type u} (v : Fin 47 → α) : Fin 24 → α :=
  fun i => v ⟨22+i.val,by omega⟩

variable (hZF : M.Models ZF) in
set_predicate Td_issued_aux_d / td_issued_aux_m (v:47) in M
    using hZF, hZF.1, (ZF.modelsKP hZF), (kp_pair_l (ZF.modelsKP hZF)) :=
  ⟪∃ h, fseq_end_sat_l(v[0] ,v[20] ,h,v[21]) ∧ td_aux_fields_sat_l(selectₛ(v, fun (i : Fin 12) => i.castAdd 35) ,v[19] ,h,v[21])⟫

noncomputable def td_issued_aux0_m : Formula 1 47 := td_issued_aux_m Term.bound

theorem td_issued_aux0_closed_l : td_issued_aux0_m.FreeClosed :=
  td_issued_aux_m_freeClosed _ (fun _ => rfl)

structure Td_issued_d (I : kpair_convention_l.Interpretation M) (v : Fin 47 → M.Domain) : Prop where
  control : Formula.satisfies (⟨fun i => v (i.castAdd 28),fun _ => v 0⟩ : Env M 19) td_control0_m
  round : M.mem (v 19) (v 0)
  time : M.mem (v 46) (v 0)
  history : Fn0_d (v 46) (v 12) (v 20)
  position : M.mem (v 20) (v 18)
  clock : M.IsOrdinalDivision I (v 46) (v 4) (v 19) (v 2)
  event : Tg_event_d I (v 4) (v 19) (v 1) (v 20) (v 21)
  payload : Td_issue_payload_d I (v 0) (v 5) (v 9) (v 10) (v 21) (td_issued_payload_d v)
  auxiliary : Formula.satisfies (⟨v,fun _ => v 0⟩ : Env M 47) td_issued_aux0_m

attribute [local simp] td_control0_closed_l td_issued_aux0_closed_l

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Td_issued_fields_d / td_issued_fields_m (v:47) in M
    using I, td_control0_closed_l, td_issued_aux0_closed_l :=
  ⟪Formula.satisfies_bind_closed_l[⟨td_control0_m,td_control0_closed_l⟩] (v[0] ,selectₛ(v, fun (i : Fin 19) => i.castAdd 28)) ∧
    (v[19] ∈ v[0] ∧ v[46] ∈ v[0] ∧ Fn0_d(v[46] ,v[12] ,v[20]) ∧
      v[20] ∈ v[18] ∧ Formula.satisfies_isOrdinalDivision_iff(v[46] ,v[4] ,v[19] ,v[2]) ∧
      Tg_event_d(v[4] ,v[19] ,v[1] ,v[20] ,v[21])) ∧
    Td_issue_payload_d(v[0] ,v[5] ,v[9] ,v[10] ,v[21] ,selectₛ(v, fun (i : Fin 24) => (Fin.natAdd 22 i).castAdd 1)) ∧
    Formula.satisfies_bind_closed_l[⟨td_issued_aux0_m,td_issued_aux0_closed_l⟩] (v[0] ,v)⟫

noncomputable def td_issued0_m : Formula 1 47 := td_issued_fields_m Term.bound

@[simp] theorem td_issued0_closed_l : td_issued0_m.FreeClosed :=
  td_issued_fields_m_freeClosed _ (fun _ => rfl)

theorem td_issued_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M) (ρ : Env M 47) :
    Formula.satisfies ρ td_issued0_m ↔ Td_issued_d I ρ.bound := by
  rw [td_issued0_m, td_issued_fields_sat_l I hE]
  unfold Td_issued_fields_d
  exact ⟨fun ⟨a,⟨b,c,d,e,f,g⟩,h,i⟩ => ⟨a,b,c,d,e,f,g,h,i⟩,
    fun h => ⟨h.control,⟨h.round,h.time,h.history,h.position,h.clock,h.event⟩,h.payload,h.auxiliary⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 47 槽 issued 句的语义读取接口。读者只消费实际外延性与给定解释。 -/
theorem td_issued_read_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (ρ : Env M 47) (h : Formula.satisfies ρ td_issued0_m) : Td_issued_d I ρ.bound :=
  (td_issued_sat_l I hE ρ).mp h

/-- 47 槽 issued 句的语义生产接口；不构造额外见证，直接回写已有记录。 -/
theorem td_issued_produce_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (ρ : Env M 47) (h : Td_issued_d I ρ.bound) : Formula.satisfies ρ td_issued0_m :=
  (td_issued_sat_l I hE ρ).mpr h

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 合法有限历史中旧回答的回读

先限制到回答时刻，再追加历史中同一项；所得前缀的合法性给出原
Td_answer。高度码从当时的实际 Q 行读取，不把旧模型的查询语义作为
当前模型中的假设。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem Td_rules_d.answer_at_l {p : Tg_params_d M.Domain} {X F L G J h i n v : M.Domain}
    (rules : Td_rules_d hZF p X F L J) (space : Fseq_space_d I p.ω X F)
    (legal : Cg_legal_d (M := M) F L G) (hh : M.mem h G)
    (hi : M.mem i p.ω) (fn : Fn0_d i X h) (hn : M.mem n p.ω)
    (event : Tg_event_d I p.c n p.a h v) :
    ∃ s, M.MemberSubset s h ∧ Td_answer_d hZF p n s v := by
  obtain_dep ⟨j,div,value⟩ := event
  have hKP := ZF.modelsKP hZF
  have fj := (fn.bound_l value).1
  have hj := rules.omega.transitive hKP i hi j fj
  obtain_dep ⟨s,cut⟩ := ZF.exists_restriction hZF I h j
  have fs := cut.isSetFunctionFromTo (fn0_function_l hKP fn)
    ((rules.omega.members_areOrdinals hKP i hi).transitive j fj)
  have sub := (ds_restrict_iff_l I fs (fn0_function_l hKP fn).1).mp cut
  obtain_dep ⟨k,t,hk,ft,endt⟩ := ZF.fseq_end_exists_l I hZF rules.omega hj fs (fn.bound_l value).2
  have th := ds_append_sub_l I hZF.1 fs endt sub value
  have check := ((rules.checks t).mp
    (((legal h).mp hh).2 t ((space t).mpr ⟨k,hk,ft⟩) th)).2
  obtain_dep ⟨hc,_⟩ := tg_clock_l hZF rules.omega rules.empty rules.one rules.two rules.three hi
  have step := (td_step_read_l hZF (rules.omega.members_areOrdinals hKP j hj)
    (rules.omega.members_areOrdinals hKP p.c hc) ⟨p.b,rules.three.predecessor_mem⟩ hn div).mp
      (check.end_l hZF (fn0_of_function_l hKP fs) endt)
  have ae : p.a ≠ p.e := fun eq => rules.empty p.e (eq ▸ rules.one.predecessor_mem)
  have ab : p.a ≠ p.b := fun eq => KP.mem_irrefl_d hKP p.a (eq.symm ▸ rules.two.predecessor_mem)
  exact ⟨s,sub,step.elim (fun h => (ae h.1).elim)
    (fun h => h.elim And.right (fun h => (ab h.1).elim))⟩

/-- 旧回答事件及原表行共同给出高度码；输入只需原 issued 和被读取事件。 -/
theorem td_issued_height_l (ι : Env M 47) (issued : Formula.satisfies ι td_issued0_m)
    {a b ℓ j κ u τ w d q n m B U D : M.Domain}
    (request : Tg_event_d I (ι.bound 4) (ι.bound 22) (ι.bound 1) (ι.bound 20) a)
    (move : Td_move_d a ℓ j κ u)
    (answer : Tg_event_d I (ι.bound 4) (ι.bound 22) (ι.bound 2) (ι.bound 20) b)
    (pair : KPair_d M b τ w) (arity : Td_arity_d I j d q n m)
    (earlier : M.mem (ι.bound 22) (ι.bound 19))
    (rank : V_d I τ B) (constants : ∀ x, M.mem x U ↔ M.mem x B ∨ x = τ)
    (pool : Tt_pool_d I (ι.bound 0) m U D) :
    ∃ ph, Tg_height_query_d I (ι.bound 0) n m U D ph ∧ M.mem ph w := by
  have hKP := ZF.modelsKP hZF
  have state := (td_issued_sat_l I hZF.1 ι).mp issued
  have control := state.control
  simp only [td_control0_m, td_control_fields_m,tg_control_prefix_l,Formula.satisfies_conj_iff] at control
  let p := tg_control_params_d (fun i => ι.bound (i.castAdd 28))
  have rules : Td_rules_d hZF p (ι.bound 12) (ι.bound 13) (ι.bound 14) (ι.bound 16) :=
    (td_rules_sat_l hZF _ tg_control_params_l (.bound 12) (.bound 13) (.bound 14) (.bound 16)).mp control.2.2.1
  have position := (cg_control_sat_l I hZF.1 false ..).mp control.2.1
  obtain_dep ⟨h,sub,valid⟩ := rules.answer_at_l hZF position.space position.legal
    ((position.positions _).mp state.position).1 state.time state.history
      (rules.omega.transitive hKP _ state.round _ earlier) answer
  obtain_dep ⟨a',ℓ',j',κ',u',τ',w',d',q',n',m',_,_,_,_,_,_,_,C,V,Du,Dw,pn,pm,pp,pb,ph,
    _,_,_,_,_,_,_,_,_,request',move',pair',arity',_,hτ,queryRequest,queryRow,_,reply⟩ := valid
  obtain_dep ⟨hc,_⟩ := tg_clock_l hZF rules.omega rules.empty rules.one rules.two rules.three state.time
  have request' : Tg_event_d I (ι.bound 4) (ι.bound 22) (ι.bound 1) (ι.bound 20) a' := by
    obtain_dep ⟨i,div,p,pair,hp⟩ := request'
    exact ⟨i,div,p,pair,sub p hp⟩
  have eq := request'.unique_l hZF (rules.omega.members_areOrdinals hKP _ hc)
    (fn0_function_l hKP state.history).1 request
  subst a'
  obtain_dep ⟨eℓ,ej,eκ,eu⟩ := move'.unique_l move
  subst ℓ' j' κ' u'
  obtain ⟨eτ,ew⟩ := kpair_injective_l M pair' pair
  subst τ' w'
  obtain_dep ⟨ed,eq,en,em⟩ := arity'.unique_l hZF arity
  subst d' q' n' m'
  have tables := control.1
  simp only [td_tables_m,Formula.satisfies_conj_iff] at tables
  have read := tables.1.2.2.2
  simp only [Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    tg_query_request_sat_l hZF,td_query_data_sat_l hZF.1] at read
  have row := read τ hτ j (ι.bound 1) C V Du Dw pn pm pp pb ph queryRequest queryRow
  simp only [Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,td_arity_sat_l I hZF.1,
    v_sat_l I hZF.1,tt_constants0_sat_l hZF.1,tt_pool_sat_l I hKP,
    tg_height_query_sat_l I hKP] at row
  obtain_dep ⟨d',q',n',m',arity',base,constants',_,pool',_,_,_,_,height,_⟩ := row
  change Td_arity_d I j d' q' n' m' at arity'
  obtain_dep ⟨ed,eq,en,em⟩ := arity'.unique_l hZF arity
  subst d' q' n' m'
  have eB : C = B := ZF.v_unique_l I hZF base rank
  subst C
  have eU := hZF.1.eq_of_same_members V U (fun x => (constants' x).trans (constants x).symm)
  subst V
  have eD : Dw = D := pool'.unique_l hZF.1 I pool
  subst Dw
  obtain_dep ⟨_,_,_,_,_,_,member⟩ := reply
  exact ⟨ph,height,member⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原控制实际产生完整请求

任意合法辅助末步读取自身 E 行及固定 P 表，组装全部四十七槽。
首轮和后续轮使用同一构造；首轮的重置性来自零轮没有历史可回指。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem td_control_issue_l (ρ : Env M 19) (control : Formula.satisfies ρ td_control0_m)
    {n h a j t : M.Domain}
    (hn : M.mem n (ρ.bound 0)) (hj : M.mem j (ρ.bound 0))
    (fn : Fn0_d j (ρ.bound 12) h) (position : M.mem h (ρ.bound 18))
    (clock : M.IsOrdinalDivision I j (ρ.bound 4) n (ρ.bound 2))
    (event : Tg_event_d I (ρ.bound 4) n (ρ.bound 1) h a)
    (ending : Fseq_end_d I (ρ.bound 0) h t a)
    (aux : Td_aux_d hZF (tg_control_params_d ρ.bound) n t a) :
    ∃ ψ : Env M 47,
      (∀ i : Fin 19, ψ.bound (i.castAdd 28) = ρ.bound i) ∧
      ψ.bound 19 = n ∧ ψ.bound 20 = h ∧ ψ.bound 21 = a ∧ ψ.bound 46 = j ∧
      Formula.satisfies ψ td_issued0_m := by
  have data := control
  simp only [td_control0_m, td_control_fields_m,tg_control_prefix_l,Formula.satisfies_conj_iff] at data
  have rules := (td_rules_sat_l hZF _ tg_control_params_l (.bound 12) (.bound 13) (.bound 14) (.bound 16)).mp data.2.2.1
  have parsed := aux
  obtain_dep ⟨ℓ,k,κ,u,d,q,N,m,_,_,_,_,_,_,_,_,_,_,_,B,U,E,g₀,g₁,g₂,g₃,
    move,hk,hκ,arity,_,_,request,_,_,ee,_⟩ := parsed
  obtain_dep ⟨d',q',N',m',arity',hd,hq,hN,hm⟩ := td_arity_exists_l hZF rules.omega hk
  obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := arity'.unique_l hZF arity
  have tables := data.1
  simp only [td_tables_m,Formula.satisfies_conj_iff] at tables
  have programs := tables.1.2.2.1
  simp only [Formula.satisfies_forallMem_iff,Formula.satisfies_exists_iff,
    tg_program_data_sat_l hZF.1,Definitional.Term.eval_weaken] at programs
  obtain_dep ⟨b,z,s₀,s₁,s₂,s₃,s₄,s₅,s₆,program⟩ := programs q' hq
  let ψ : Env M 47 := ⟨fun i =>
    [ρ.bound 0,ρ.bound 1,ρ.bound 2,ρ.bound 3,ρ.bound 4,ρ.bound 5,ρ.bound 6,
      ρ.bound 7,ρ.bound 8,ρ.bound 9,ρ.bound 10,ρ.bound 11,ρ.bound 12,ρ.bound 13,
      ρ.bound 14,ρ.bound 15,ρ.bound 16,ρ.bound 17,ρ.bound 18,n,h,a,
      ℓ,k,κ,u,d',q',N',m',B,U,E,g₀,g₁,g₂,g₃,b,z,s₀,s₁,s₂,s₃,s₄,s₅,s₆,j].get i,ρ.free⟩
  have head : ∀ i : Fin 19, ψ.bound (i.castAdd 28) = ρ.bound i := by
    intro i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))))))))))))))) i
  refine_pack ⟨ψ,head,rfl,rfl,rfl,rfl,(td_issued_sat_l I hZF.1 ψ).mpr
    ⟨?_,hn,hj,fn,position,clock,event,⟨move,hk,hκ,arity,hd,hq,hN,hm,request.1,ee,program⟩,?_⟩⟩
  · exact (Formula.closed_env_l td_control0_m td_control0_closed_l (funext head)).mpr control
  · simp only [td_issued_aux0_m, td_issued_aux_m, Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      fseq_end_sat_l I hZF.1,td_aux_fields_sat_l hZF]
    exact ⟨t,ending,aux⟩

/-- 同一控制的首个实际策略值给出零轮完整请求。 -/
theorem td_issued_start_l (ρ : Env M 19) (control : Formula.satisfies ρ td_control0_m) :
    ∃ ψ : Env M 47,
      (∀ i : Fin 19, ψ.bound (i.castAdd 28) = ρ.bound i) ∧
      Formula.satisfies ψ td_issued0_m ∧ ψ.bound 19 = ρ.bound 1 ∧
      ψ.bound 23 = ρ.bound 1 ∧
      Rd_entry_d (ρ.bound 1) (ψ.bound 21) (ρ.bound 17) ∧
      Fseq_end_d I (ρ.bound 0) (ψ.bound 20) (ρ.bound 1) (ψ.bound 21) := by
  have data := control
  simp only [td_control0_m, td_control_fields_m,tg_control_prefix_l,Formula.satisfies_conj_iff] at data
  have rules := (td_rules_sat_l hZF _ tg_control_params_l (.bound 12) (.bound 13) (.bound 14) (.bound 16)).mp data.2.2.1
  have strategy := (cg_control_sat_l I hZF.1 false ..).mp data.2.1
  obtain_dep ⟨a,h,j,_,value,ending,hj,_,fn,position,clock,aux,event,ℓ,κ,u,move⟩ :=
    rules.start_l hZF strategy
  have hn := num_mem_l hZF.1 rules.omega (show Num_d 0 (ρ.bound 1) from rules.empty)
  obtain_dep ⟨ψ,head,round,history,played,time,valid⟩ :=
    td_control_issue_l hZF ρ control hn hj fn position clock event ending aux
  have payload := (td_issued_sat_l I hZF.1 ψ).mp valid |>.payload
  have parsed : Td_move_d a (ψ.bound 22) (ψ.bound 23) (ψ.bound 24) (ψ.bound 25) :=
    played ▸ payload.1
  have reset := (parsed.unique_l move).2.1
  exact_pack ⟨ψ,head,valid,round,reset,played.symm ▸ value,history.symm ▸ played.symm ▸ ending⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 合法回答之后的实数落子及下一完整请求

偶数轮使用给定字母，奇数轮读取原策略。随后同一策略给出辅助走法，
其载荷由原 E 行和原 P 表总性构造；域增长从实际前轮事件读取。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 原控制把实际合法回答追加到历史；此步不涉及辅助字母的枚举。 -/
theorem td_issued_answer_history_l (ι : Env M 47) (issued : Formula.satisfies ι td_issued0_m)
    (b : M.Domain)
    (answer : Formula.satisfies
      (⟨fun k => [ι.bound 0,ι.bound 1,ι.bound 2,ι.bound 3,ι.bound 4,ι.bound 5,
        ι.bound 6,ι.bound 7,ι.bound 8,ι.bound 9,ι.bound 10,ι.bound 11,
        ι.bound 19,ι.bound 20,b].get k,ι.free⟩ : Env M 15) td_answer0_m) :
    ∃ h j, Fseq_end_d I (ι.bound 0) h (ι.bound 20) b ∧
      M.mem j (ι.bound 0) ∧ M.SuccessorOf j (ι.bound 46) ∧
      Fn0_d j (ι.bound 12) h ∧ M.mem h (ι.bound 18) ∧
      M.IsOrdinalDivision I j (ι.bound 4) (ι.bound 19) (ι.bound 3) ∧
      Tg_event_d I (ι.bound 4) (ι.bound 19) (ι.bound 2) h b := by
  have data := (td_issued_sat_l I hZF.1 ι).mp issued
  have control := data.control
  simp only [td_control0_m, td_control_fields_m,tg_control_prefix_l,Formula.satisfies_conj_iff] at control
  have advance := control.2.2.2.2.2.1
  simp only [td_answer_control_fields_m,Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,fn0_sat_l hZF.1,Formula.satisfies_isOrdinalDivision_iff I hZF.1,
    Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,fseq_end_sat_l I hZF.1,
    Formula.satisfies_mem_iff,Formula.satisfies_isSuccessor_iff,tg_event_sat_l I hZF.1,
    Definitional.Term.eval_weaken,td_answer_fields_m, Formula.satisfies_bind] at advance
  exact advance (ι.bound 46) data.time (ι.bound 19) data.round (ι.bound 20) data.position b
    data.history data.clock ((Formula.closed_env_l td_answer0_m td_answer0_closed_l (by
      funext k
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
            (Fin.cases rfl (fun k => Fin.elim0 k))))))))))))))) k)).mp answer)

theorem td_issued_next_l (ι : Env M 47) (issued : Formula.satisfies ι td_issued0_m)
    {b h j x : M.Domain}
    (answer : Fseq_end_d I (ι.bound 0) h (ι.bound 20) b)
    (hj : M.mem j (ι.bound 0)) (fn : Fn0_d j (ι.bound 12) h) (position : M.mem h (ι.bound 18))
    (clock : M.IsOrdinalDivision I j (ι.bound 4) (ι.bound 19) (ι.bound 3))
    (input : M.mem x (ι.bound 6)) :
    ∃ y t, ∃ ψ : Env M 47,
      M.mem y (ι.bound 6) ∧
      (Gm_even_d I (ι.bound 0) (ι.bound 19) → y = x) ∧
      (¬ Gm_even_d I (ι.bound 0) (ι.bound 19) → Rd_entry_d h y (ι.bound 17)) ∧
      Fseq_end_d I (ι.bound 0) t h y ∧
      Fseq_end_d I (ι.bound 0) (ψ.bound 20) t (ψ.bound 21) ∧
      Rd_entry_d t (ψ.bound 21) (ι.bound 17) ∧
      (∀ i : Fin 19, ψ.bound (i.castAdd 28) = ι.bound (i.castAdd 28)) ∧
      M.SuccessorOf (ψ.bound 19) (ι.bound 19) ∧ Formula.satisfies ψ td_issued0_m ∧
      M.mem (ι.bound 24) (ψ.bound 24) ∧ M.MemberSubset h (ψ.bound 20) := by
  have hKP := ZF.modelsKP hZF
  have state := (td_issued_sat_l I hZF.1 ι).mp issued
  have control := state.control
  simp only [td_control0_m, td_control_fields_m,tg_control_prefix_l,Formula.satisfies_conj_iff] at control
  let p := tg_control_params_d (fun i => ι.bound (i.castAdd 28))
  have rules : Td_rules_d hZF p (ι.bound 12) (ι.bound 13) (ι.bound 14) (ι.bound 16) :=
    (td_rules_sat_l hZF _ tg_control_params_l (.bound 12) (.bound 13) (.bound 14) (.bound 16)).mp control.2.2.1
  have strategy := (cg_control_sat_l I hZF.1 false ..).mp control.2.1
  have geometry := control.2.2.2.2.2.2.2.2.2
  simp only [td_geometry_fields_m,Formula.satisfies_conj_iff,v_sat_l I hZF.1,
    Formula.satisfies_mem_iff] at geometry
  have letters : M.MemberSubset p.A (ι.bound 12) :=
    (v_transitive_l I geometry.2.1) p.A geometry.2.2.1
  have choose : ∃ y, M.mem y p.A ∧
      (Gm_even_d I p.ω (ι.bound 19) → y = x) ∧
      (¬ Gm_even_d I p.ω (ι.bound 19) → Rd_entry_d h y (ι.bound 17)) ∧
      Tg_digit_end_d hZF p (ι.bound 12) (ι.bound 18) j (ι.bound 19) h y := by
    by_cases even : Gm_even_d I p.ω (ι.bound 19)
    · exact ⟨x,input,fun _ => rfl,fun no => (no even).elim,
        rules.digit_l hZF strategy hj state.round position fn clock even input letters⟩
    · obtain_dep ⟨y,hy,value,ending⟩ :=
        rules.digit_strategy_l hZF strategy hj state.round position fn clock even
      exact ⟨y,hy,fun yes => (even yes).elim,fun _ => value,ending⟩
  obtain_dep ⟨y,hy,even,odd,t,j₁,n,et,hj₁,hn,sj₁,sn,ft,ht,clock₁,digit⟩ := choose
  obtain_dep ⟨a,h',j₂,_,value,eh,hj₂,_,fh,hh,clock₂,aux,event⟩ :=
    rules.aux_l hZF strategy hj₁ hn ht ft clock₁
  obtain_dep ⟨ψ,head,round,history,played,_,valid⟩ := td_control_issue_l hZF
    ⟨fun i => ι.bound (i.castAdd 28),fun _ => ι.bound 0⟩ state.control
      hn hj₂ fh hh clock₂ event eh aux
  obtain_dep ⟨ℓ,k,κ,u,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    move,_,_,_,_,_,_,_,_,_,_,_,growth,_⟩ := aux
  have next := (td_issued_sat_l I hZF.1 ψ).mp valid
  have parsed : Td_move_d a (ψ.bound 22) (ψ.bound 23) (ψ.bound 24) (ψ.bound 25) :=
    played ▸ next.payload.1
  have eqκ := (move.unique_l parsed).2.2.1
  have increase : M.mem (ι.bound 24) (ψ.bound 24) := by
    rw [← eqκ]
    rcases growth with ⟨zero,_⟩ | ⟨n₀,a₀,ℓ₀,k₀,κ₀,u₀,sn₀,event₀,move₀,above⟩
    · exact (rules.empty (ι.bound 19) (Eq.mp (congrArg (M.mem (ι.bound 19)) zero) sn.predecessor_mem)).elim
    · have ordinal := rules.omega.members_areOrdinals hKP (ι.bound 19) state.round
      have eq := sn.predecessor_eq hZF.1 ordinal sn₀
      subst n₀
      obtain_dep ⟨hc,_⟩ := tg_clock_l hZF rules.omega rules.empty rules.one rules.two rules.three state.time
      have clockOrdinal := rules.omega.members_areOrdinals hKP p.c hc
      have oldEvent := (state.event.end_l answer).end_l et
      have eq := event₀.unique_l hZF clockOrdinal (fn0_function_l hKP ft).1 oldEvent
      subst a₀
      obtain_dep ⟨_,_,eq,_⟩ := move₀.unique_l state.payload.1
      exact (show κ₀ = ι.bound 24 from eq) ▸ above
  exact_pack ⟨y,t,ψ,hy,even,odd,et,history.symm ▸ played.symm ▸ eh,played.symm ▸ value,
    head,round.symm ▸ sn,valid,increase,
    fun z hz => history.symm ▸ eh.subset_l I z (et.subset_l I z hz)⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## demanding 实际偶数边上的尝试树秩下降

原 II 胜策的控制记录含有实际秩函数。每个完整回合将任意已选秩函数
沿同一原边运输，再由历史的严格延长得到新秩值小于旧秩值的像。
结论保留原秩函数的像，因此下一轮无需重选秩；不假定辅助域可数或节点良基。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u

/-- 起点确有秩；任意已选秩都沿同一边给出下降，供逐轮保留。 -/
structure Td_rank_step_d {N P : Structure.{u}}
    (j : N.Domain → P.Domain → Prop) (v : Fin 47 → N.Domain) (w : Fin 47 → P.Domain) : Prop where
  ranked : ∃ α F, Cg_rank_d (v 0) (v 12) (v 18) α F
  descent : ∀ α F, Cg_rank_d (v 0) (v 12) (v 18) α F →
    ∃ a : N.Domain, ∃ β G b d : P.Domain,
      Rd_entry_d (v 20) a F ∧ j α β ∧ j F G ∧ j a b ∧
      Cg_rank_d (w 0) (w 12) (w 18) β G ∧ Rd_entry_d (w 20) d G ∧ P.mem d b

variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 完整请求中的原控制直接提供尝试树的实际秩。 -/
theorem td_issued_rank_l (hKP : M.Models KP) (ι : Env M 47)
    (issued : Formula.satisfies ι td_issued0_m) :
    ∃ α F, Cg_rank_d (ι.bound 0) (ι.bound 12) (ι.bound 18) α F := by
  have data := (td_issued_sat_l (kp_pair_l hKP) hKP.1 ι).mp issued |>.control
  simp only [td_control0_m, td_control_fields_m,tg_control_prefix_l,Formula.satisfies_conj_iff] at data
  have rank := data.2.2.2.2.2.2.2.1
  simp only [cg_rank_m,Formula.satisfies_exists_iff] at rank
  obtain_dep ⟨α,F,rank⟩ := rank
  exact ⟨α,F,(cg_rank0_sat_l hKP ..).mp rank⟩

/-- 只消费本回合已经构造的原边、回答历史及下一请求。 -/
theorem Smap_d.demand_rank_step_l
    {Ω c X R d Y S j : M.Domain} (hΩ : M.IsOmega Ω)
    (mx : Smdl_d I c X R) (my : Smdl_d I d Y S) (map : Smap_d I Ω c d X Y j)
    (hN : (smdl_structure_l I (R := R) mx.2.1).Models KP)
    (hP : (smdl_structure_l I (R := S) my.2.1).Models KP)
    (ι : Env (smdl_structure_l I (R := R) mx.2.1) 47)
    (issued : Formula.satisfies ι td_issued0_m)
    (ι' ψ : Env (smdl_structure_l I (R := S) my.2.1) 47)
    (points : ∀ i, Rd_entry_d (ι.bound i).val (ι'.bound i).val j)
    (head : ∀ i : Fin 19, ψ.bound (i.castAdd 28) = ι'.bound (i.castAdd 28))
    (next : Formula.satisfies ψ td_issued0_m)
    {h b : (smdl_structure_l I (R := S) my.2.1).Domain}
    (ending : Fseq_end_d (kp_pair_l hP) (ι'.bound 0) h (ι'.bound 20) b)
    (history : (smdl_structure_l I (R := S) my.2.1).MemberSubset h (ψ.bound 20)) :
    Td_rank_step_d (N := smdl_structure_l I (R := R) mx.2.1)
      (P := smdl_structure_l I (R := S) my.2.1)
      (fun x y => Rd_entry_d x.val y.val j) ι.bound ψ.bound := by
  let N := smdl_structure_l I (R := R) mx.2.1
  let P := smdl_structure_l I (R := S) my.2.1
  have source := (td_issued_sat_l (kp_pair_l hN) hN.1 ι).mp issued
  have target := (td_issued_sat_l (kp_pair_l hP) hP.1 ψ).mp next
  -- 回答新增的末项不在旧历史中，而下一请求仍保留该项。
  have sub : P.MemberSubset (ι'.bound 20) (ψ.bound 20) :=
    fun x hx => history x (ending.subset_l (kp_pair_l hP) x hx)
  have ne : ι'.bound 20 ≠ ψ.bound 20 := by
    intro eq
    obtain_dep ⟨n,m,last⟩ := ending
    obtain_dep ⟨p,pair,hp⟩ := last.last_value
    have hp' : P.mem p (ι'.bound 20) := eq.symm ▸ history p hp
    have mm := (last.prefix_sequence.2.2.2 m).mpr ⟨b,p,pair,hp'⟩
    exact last.prefix_sequence.2.1.wellOrder.linear.irrefl m mm mm
  refine ⟨td_issued_rank_l hN ι issued,?_⟩
  intro α F rank
  obtain_dep ⟨a,_,value⟩ := rank.function.2.1 (ι.bound 20) source.position
  obtain_dep ⟨β,hβ,iα⟩ := map.1.1.2.2 α.val α.property
  obtain_dep ⟨G,hG,iF⟩ := map.1.1.2.2 F.val F.property
  obtain_dep ⟨b,hb,ia⟩ := map.1.1.2.2 a.val a.property
  let β' : P.Domain := ⟨β,hβ⟩
  let G' : P.Domain := ⟨G,hG⟩
  let b' : P.Domain := ⟨b,hb⟩
  let φ : Formula 1 7 := .conj
    (cg_rank0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (rd_entry0_m (.bound 5) (.bound 6) (.bound 4))
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]
  let ν : Env N 7 := ⟨fun i => [ι.bound 0,ι.bound 12,ι.bound 18,α,F,ι.bound 20,a].get i,fun _ => α⟩
  let η : Env P 7 := ⟨fun i => [ι'.bound 0,ι'.bound 12,ι'.bound 18,β',G',ι'.bound 20,b'].get i,fun _ => β'⟩
  -- 同一公式运输秩证书与旧历史的秩值，保证下降所比较的是原值的像。
  have valid : Formula.satisfies ν φ := (Formula.satisfies_conj_iff ..).mpr
    ⟨(cg_rank0_sat_l hN ..).mpr rank,(rd_entry0_sat_l hN.1 ..).mpr value⟩
  have images : ∀ i, Rd_entry_d (ν.bound i).val (η.bound i).val j :=
    Fin.cases (points 0) (Fin.cases (points 12) (Fin.cases (points 18)
      (Fin.cases iα (Fin.cases iF (Fin.cases (points 20) (Fin.cases ia (fun i => Fin.elim0 i)))))))
  have moved := (smap_source_l I hZF hΩ mx my map φ closed ν η images).mp valid
  obtain_dep ⟨rank',value'⟩ := (Formula.satisfies_conj_iff ..).mp moved
  have rank' : Cg_rank_d (ι'.bound 0) (ι'.bound 12) (ι'.bound 18) β' G' :=
    (cg_rank0_sat_l hP ..).mp rank'
  have value' : Rd_entry_d (ι'.bound 20) b' G' := (rd_entry0_sat_l hP.1 ..).mp value'
  have h0 : ι'.bound 0 = ψ.bound 0 := (head 0).symm
  have h12 : ι'.bound 12 = ψ.bound 12 := (head 12).symm
  have h18 : ι'.bound 18 = ψ.bound 18 := (head 18).symm
  have rankNext : Cg_rank_d (ψ.bound 0) (ψ.bound 12) (ψ.bound 18) β' G' :=
    h0 ▸ h12 ▸ h18 ▸ rank'
  obtain_dep ⟨d,_,last⟩ := rankNext.function.2.1 (ψ.bound 20) target.position
  exact_pack ⟨a,β',G',b',d,value,iα,iF,ia,rankNext,last,
    rankNext.proper (ι'.bound 20) (ψ.bound 20) b' d value' last sub ne⟩

end YesMetaZFC.SetTheory.LargeCardinal
