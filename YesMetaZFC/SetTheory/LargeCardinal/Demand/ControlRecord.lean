import YesMetaZFC.SetTheory.LargeCardinal.Demand.Setup
import YesMetaZFC.SetTheory.LargeCardinal.Game.CatalogRead
import YesMetaZFC.SetTheory.LargeCardinal.Types.ElasticNumericTransfer
import YesMetaZFC.Model.SetTheory.Types.SubtypeUp
import YesMetaZFC.SetTheory.LargeCardinal.Demand.SeparatedGame
import YesMetaZFC.SetTheory.LargeCardinal.Game.Rank
import YesMetaZFC.SetTheory.Descriptive.Game.GameAttemptRank

/-! # 随 demanding 控制记录搬运的实际三表证书

原第一字母表 A 固定在公式参数中。查询行完整保存双池、精确元数和五条查询，
三张原表的读取、总性与函数性均由开局实际构造产生。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (hZF : M.Models ZF) in
set_predicate Td_query_total_d / td_query_total_m (ω e δ A Q) in M using hZF, hZF.1 :=
  ⟪∀ κ ∈ δ, ∀ k s, tg_query_request_sat_l(ω,κ,k,s,A) →
    ∃ x c, rd_quad_sat_l(x,κ,k,s,A) ∧ esp_entry(x,c,Q) ∧ td_query_packet_sat_l(ω,e,κ,k,s,A,c)⟫

theorem Td_setup_d.query_total_l (hZFC : M.Models ZFC) {p : Tg_params_d M.Domain} {X : M.Domain}
    (setup : Td_setup_d hZFC p X) {d} (ρ : Env M d) (ω e δ A Q : Term d)
    (hw : ω.eval ρ = p.ω) (he : e.eval ρ = p.e) (hd : δ.eval ρ = p.δ)
    (hA : A.eval ρ = p.A) (hQ : Q.eval ρ = p.Q) :
    Formula.satisfies ρ (td_query_total_m ω e δ A Q) := by
  let hZF := ZFC.models_zf_l hZFC
  simp only [td_query_total_m,Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_exists_iff,tg_query_request_sat_l hZF,
    Formula.satisfies_conj_iff,rd_quad_sat_l hZF.1,rd_entry0_sat_l hZF.1,
    td_query_packet_sat_l hZF,Definitional.Term.eval_weaken,hw,he,hd,hA,hQ]
  intro κ hk k s request
  exact setup.queries.get_l hZFC setup.limit setup.above setup.rank hk request

section
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "hKP" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l hKP

set_predicate Td_tables_d / td_tables_m (ω e δ A E P Q) in M using hZFC, hZF, hKP, hZF.1, I :=
  ⟪((∀ κ ∈ δ, ∀ n ∈ ω, ∀ B U D g h i z,
      Formula.satisfies_isLimitOrdinal_iff(κ) → tg_ee_data_sat_l(E,κ,n,B,U,D,g,h,i,z) →
      ee_language_sat_l(ω,κ,n,B,U,D,g,h,i,z)) ∧
    (∀ n b z s₀ s₁ s₂ s₃ s₄ s₅ s₆, tg_program_data_sat_l(P,n,b,z,rowₛ[s₀,s₁,s₂,s₃,s₄,s₅,s₆]) →
      ∃ a, ts_program_sat_l(ω,n,b,a,z,rowₛ[s₀,s₁,s₂,s₃,s₄,s₅,s₆])) ∧
    (∀ n ∈ ω, ∃ b z s₀ s₁ s₂ s₃ s₄ s₅ s₆,
      tg_program_data_sat_l(P,n,b,z,rowₛ[s₀,s₁,s₂,s₃,s₄,s₅,s₆])) ∧
    (∀ κ ∈ δ, ∀ k s B U Du Dw pn pm pp pb ph, tg_query_request_sat_l(ω,κ,k,s,A) →
      td_query_data_sat_l(Q,κ,k,s,A,B,U,Du,Dw,pn,pm,pp,pb,ph) →
      ∃ d q n m, td_arity_sat_l(k,d,q,n,m) ∧ v_sat_l(κ,B) ∧ tt_constants0_sat_l(κ,B,U) ∧
        tt_pool_sat_l(ω,n,U,Du) ∧ tt_pool_sat_l(ω,m,U,Dw) ∧ td_node_query_sat_l(ω,e,n,q,U,Du,s,k,pn) ∧
        tg_max_query_sat_l(ω,q,n,U,Du,pm) ∧ td_pending_query_sat_l(ω,A,e,m,q,U,Dw,k,pp) ∧
        tg_bound_query_sat_l(ω,e,n,m,U,Dw,pb) ∧ tg_height_query_sat_l(ω,n,m,U,Dw,ph) ∧
        td_reply_base_sat_l(ω,A,e,k,q,n,m,pp,pb,ph))) ∧
    Td_query_total_d(ω,e,δ,A,Q) ∧
    (∀ κ ∈ δ, ∀ n ∈ ω, Formula.satisfies_isLimitOrdinal_iff(κ) →
      ∃ B U D g h i z, tg_ee_data_sat_l(E,κ,n,B,U,D,g,h,i,z) ∧ ee_language_sat_l(ω,κ,n,B,U,D,g,h,i,z)) ∧
    esp_function(E) ∧ esp_function(P) ∧ esp_function(Q)⟫

end

@[simp] theorem td_tables_closed_l {d} (ω e δ A E P Q : Term d)
    (hw : ω.freeSupport = []) (he : e.freeSupport = []) (hd : δ.freeSupport = [])
    (hA : A.freeSupport = []) (hE : E.freeSupport = []) (hP : P.freeSupport = []) (hQ : Q.freeSupport = []) :
    (td_tables_m ω e δ A E P Q).FreeClosed := by
  simp -implicitDefEqProofs [td_tables_m,Definitional.Formula.FreeClosed,hw,he,hd,hA,hE,hP,hQ]

/-- 每个读取及总性分量均由同一 setup 的原表实际给出。 -/
theorem Td_setup_d.tables_l (hZFC : M.Models ZFC) {p : Tg_params_d M.Domain} {X : M.Domain}
    (setup : Td_setup_d hZFC p X) {d} (ρ : Env M d) (ω e δ A E P Q : Term d)
    (hw : ω.eval ρ = p.ω) (he : e.eval ρ = p.e) (hd : δ.eval ρ = p.δ) (hA : A.eval ρ = p.A)
    (hE : E.eval ρ = p.E) (hP : P.eval ρ = p.P) (hQ : Q.eval ρ = p.Q) :
    Formula.satisfies ρ (td_tables_m ω e δ A E P Q) := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  simp only [td_tables_m,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_exists_iff,
    Formula.satisfies_isLimitOrdinal_iff,tg_ee_data_sat_l hZF.1,ee_language_sat_l hZFC,
    tg_program_data_sat_l hZF.1,ts_program_sat_l hZF,tg_query_request_sat_l hZF,
    td_query_data_sat_l hZF.1,td_arity_sat_l I hZF.1,v_sat_l I hZF.1,tt_constants0_sat_l hZF.1,
    tt_pool_sat_l I (ZF.modelsKP hZF),td_node_query_sat_l I (ZF.modelsKP hZF),
    tg_max_query_sat_l I (ZF.modelsKP hZF),td_pending_query_sat_l I (ZF.modelsKP hZF),
    tg_bound_query_sat_l I (ZF.modelsKP hZF),tg_height_query_sat_l I (ZF.modelsKP hZF),
    td_reply_base_sat_l I (ZF.modelsKP hZF),
    Formula.satisfies_isFunction_iff I hZF.1,Definitional.Term.eval_weaken,
    hw,he,hd,hA,hE,hP,hQ]
  refine_pack ⟨⟨?_,?_,?_,?_⟩,setup.query_total_l hZFC ρ ω e δ A Q hw he hd hA hQ,?_,
    setup.elastic.elim (fun _ h => (fn0_function_l (ZF.modelsKP hZF) h.2.1).1),
    setup.programs.elim (fun _ h => (fn0_function_l (ZF.modelsKP hZF) h.2.1.1).1),
    (fn0_function_l (ZF.modelsKP hZF) setup.queries.1).1⟩
  · intro κ hk n hn B U D g h i z limit row
    exact setup.elastic.elim fun _ table => table.read_l hZFC hk hn limit row
  · intro n b z s₀ s₁ s₂ s₃ s₄ s₅ s₆ row
    obtain_dep ⟨H,_,table,_⟩ := setup.programs
    obtain_dep ⟨a, prog⟩ := table.read_l hZFC row
    refine ⟨a, Eq.mp ?_ prog⟩
    congr 1
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))) i
  · intro n hn
    obtain_dep ⟨H,_,table,_⟩ := setup.programs
    obtain_dep ⟨b,z,σ,_,row,_⟩ := table.get_l hZFC hn
    have eq : Fin.cases (σ 0) (Fin.cases (σ 1) (Fin.cases (σ 2) (Fin.cases (σ 3)
        (Fin.cases (σ 4) (Fin.cases (σ 5) (fun _ => σ 6)))))) = σ := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) i
    exact_pack ⟨b,z,σ 0,σ 1,σ 2,σ 3,σ 4,σ 5,σ 6,eq.symm ▸ row⟩
  · intro κ hk k s B U Du Dw pn pm pp pb ph request row
    exact setup.queries.read_l hZFC hk request row
  · intro κ hk n hn limit
    obtain_dep ⟨D,table⟩ := setup.elastic
    obtain_dep ⟨B,U,E,q,row,language⟩ := table.get_l hZFC hk hn limit
    exact_pack ⟨B,U,E,q.largest,q.domain,q.inaccessible,q.stretch,row,language⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## demanding 历史中的原实数字母与 II 策略回复

偶数轮保留对手给定的原字母，奇数轮读取同一 II 策略。
数字阶段的结束式与普通类型游戏相同，直接共用；合法性读取真正的 Td_check。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem Td_rules_d.digit_l {p : Tg_params_d M.Domain} {X F L G J σ R i n h v : M.Domain}
    (rules : Td_rules_d hZF p X F L J) (control : Cg_control_d I false p.ω p.e X F L G J σ R)
    (hi : M.mem i p.ω) (hn : M.mem n p.ω) (hh : M.mem h R) (fh : Fn0_d i X h)
    (div : M.IsOrdinalDivision I i p.c n p.b) (even : Gm_even_d I p.ω n) (hv : M.mem v p.A) (letters : M.MemberSubset p.A X) :
    Tg_digit_end_d hZF p X R i n h v := by
  have hvX := letters v hv
  obtain_dep ⟨hc, _⟩ := tg_clock_l hZF rules.omega rules.empty rules.one rules.two rules.three hi
  have oc := rules.omega.members_areOrdinals (ZF.modelsKP hZF) p.c hc
  obtain_dep ⟨j, t, hj, ft, endt⟩ := ZF.fseq_end_exists_l I hZF rules.omega hi (fn0_function_l (ZF.modelsKP hZF) fh) hvX
  have fn := fn0_of_function_l (ZF.modelsKP hZF) ft
  obtain_dep ⟨a, b, d⟩ := endt
  have ej := d.source.2.2.2.eq hZF.1 ft.2.1
  have ei := d.prefix_sequence.2.2.2.eq hZF.1 (fn0_function_l (ZF.modelsKP hZF) fh).2.1
  have succ : M.SuccessorOf j i := ej ▸ ei ▸ d.length_successor
  have endt : Fseq_end_d I p.ω t h v := ⟨a, b, d⟩
  have check := td_check_end_l hZF hj succ fn fh endt ⟨n, p.b, hn, div, Or.inr (Or.inr ⟨rfl, hv⟩)⟩
  have legal := (rules.checks t).mpr ⟨(control.space t).mpr ⟨j, hj, ft⟩, check⟩
  have turn := (rules.owner.read_l hZF (rules.omega.isOrdinal (ZF.modelsKP hZF)) oc ⟨p.b, rules.three.predecessor_mem⟩ hi hn div).mpr
    (Or.inr ⟨rfl, even⟩)
  obtain_dep ⟨m, next, hm⟩ := rules.omega.1.2 n hn
  exact_pack ⟨t, j, m, endt, hj, hm, succ, next, fn, control.step i h v t hi hh hvX fh endt (Or.inl ⟨turn, legal⟩),
    tg_division_cycle_l hZF oc div rules.three next succ rules.empty, i, div, ei ▸ d.last_value⟩

theorem Td_rules_d.digit_strategy_l {p : Tg_params_d M.Domain} {X F L G J σ R i n h : M.Domain}
    (rules : Td_rules_d hZF p X F L J) (control : Cg_control_d I false p.ω p.e X F L G J σ R)
    (hi : M.mem i p.ω) (hn : M.mem n p.ω) (hh : M.mem h R) (fh : Fn0_d i X h)
    (div : M.IsOrdinalDivision I i p.c n p.b) (odd : ¬ Gm_even_d I p.ω n) :
    ∃ v, M.mem v p.A ∧ Rd_entry_d h v σ ∧ Tg_digit_end_d hZF p X R i n h v := by
  obtain_dep ⟨hc, _⟩ := tg_clock_l hZF rules.omega rules.empty rules.one rules.two rules.three hi
  have oc := rules.omega.members_areOrdinals (ZF.modelsKP hZF) p.c hc
  have ne₀ : p.b ≠ p.e := fun eq => rules.empty p.a (eq ▸ rules.two.predecessor_mem)
  have ne₁ : p.b ≠ p.a := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) p.a (eq ▸ rules.two.predecessor_mem)
  have turn : ¬ M.mem i J := fun h => ((rules.owner.read_l hZF (rules.omega.isOrdinal (ZF.modelsKP hZF))
    oc ⟨p.b, rules.three.predecessor_mem⟩ hi hn div).mp h).elim ne₁ (fun h => odd h.2)
  obtain_dep ⟨v, hvX, value⟩ := control.strategy.2.1 h ((control.legal h).mp ((control.positions h).mp hh).1).1
  obtain_dep ⟨j, t, hj, ft, endt⟩ := ZF.fseq_end_exists_l I hZF rules.omega hi (fn0_function_l (ZF.modelsKP hZF) fh) hvX
  have position := control.step i h v t hi hh hvX fh endt (Or.inr ⟨turn, value⟩)
  have check := ((rules.checks t).mp (control.legal.current_l ((control.positions t).mp position).1)).2
  have step := (td_step_read_l hZF (rules.omega.members_areOrdinals (ZF.modelsKP hZF) i hi)
    oc ⟨p.b, rules.three.predecessor_mem⟩ hn div).mp (check.end_l hZF fh endt)
  have hv := step.elim (fun h => (ne₀ h.1).elim) (fun h => h.elim (fun h => (ne₁ h.1).elim) And.right)
  obtain_dep ⟨a, b, d⟩ := endt
  have ej := d.source.2.2.2.eq hZF.1 ft.2.1
  have ei := d.prefix_sequence.2.2.2.eq hZF.1 (fn0_function_l (ZF.modelsKP hZF) fh).2.1
  have succ : M.SuccessorOf j i := ej ▸ ei ▸ d.length_successor
  obtain_dep ⟨m, next, hm⟩ := rules.omega.1.2 n hn
  exact_pack ⟨v, hv, value, t, j, m, ⟨a, b, d⟩, hj, hm, succ, next, fn0_of_function_l (ZF.modelsKP hZF) ft, position,
    tg_division_cycle_l hZF oc div rules.three next succ rules.empty, i, div, ei ▸ d.last_value⟩

theorem td_digit_control_l {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (X F L G J σ R : Term d)
    (rules : Td_rules_d hZF (p.map_l (fun t => t.eval ρ)) (X.eval ρ) (F.eval ρ) (L.eval ρ) (J.eval ρ))
    (letters : M.MemberSubset (p.A.eval ρ) (X.eval ρ))
    (control : Cg_control_d I false (p.ω.eval ρ) (p.e.eval ρ) (X.eval ρ) (F.eval ρ) (L.eval ρ) (G.eval ρ)
      (J.eval ρ) (σ.eval ρ) (R.eval ρ)) : Formula.satisfies ρ (tg_digit_control_m p X σ R) := by
  simp only [tg_digit_control_m, tg_digit_control_fields_m, tg_digit_end_m, Formula.satisfies_forallMem_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_conj_iff, fn0_sat_l hZF.1,
    Formula.satisfies_isOrdinalDivision_iff I hZF.1, gm_even_sat_l I hZF.1, Formula.satisfies_neg_iff,
    Formula.satisfies_exists_iff, fseq_end_sat_l I hZF.1, Formula.satisfies_mem_iff,
    Formula.satisfies_isSuccessor_iff, tg_event_sat_l I hZF.1, rd_entry0_sat_l hZF.1,
    Definitional.Term.eval_weaken]
  intro i hi n hn h hh fn div
  exact ⟨fun even v hv => rules.digit_l hZF control hi hn hh fn div even hv letters,
    fun odd => rules.digit_strategy_l hZF control hi hn hh fn div odd⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原 II 胜策的完整有限控制记录

同一策略、三张固定表、实际三阶段续步及合法历史下降秩一起编码。
几何条件独立保存，有限历史的各证明不再携带未使用的大基数前提。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

section
variable (hZF : M.Models ZF)
local_alias "hKP" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l hKP

set_predicate Td_geometry_fields_d / td_geometry_fields_m (p:12 X) in M using hZF, hZF.1, hKP, I :=
  ⟪woodin_sat_l(p[5]) ∧ v_sat_l(p[5] ,X) ∧ p[6] ∈ X ∧ p[1] ∈ p[7] ∧
    tg_low_sat_l(p[0] ,p[1] ,p[5] ,p[7] ,p[8])⟫

end

noncomputable def td_geometry_m {d} (p : Tg_params_d (Term d)) (X : Term d) : Formula 1 d :=
  td_geometry_fields_m p.values_l X

@[simp] theorem td_geometry_closed_l {d} (p : Tg_params_d (Term d)) (X : Term d)
    (hp : p.closed_l) (hX : X.freeSupport = []) : (td_geometry_m p X).FreeClosed := by
  exact td_geometry_fields_m_freeClosed _ _ (p.values_closed_l hp) hX

section
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "hKP" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l hKP

/-- 十二个原参数及 X/F/L/G/J/σ/R，全程保留同一原策略。 -/
set_predicate Td_control_fields_d / td_control_fields_m (v:19) in M using hZFC, hZF, hKP, hZF.1, I :=
  ⟪Td_tables_d(v[0] ,v[1] ,v[5] ,v[6] ,v[9] ,v[10] ,v[11]) ∧
    cg_control_sat_l[false] (v[0] ,v[1] ,v[12] ,v[13] ,v[14] ,v[15] ,v[16] ,v[17] ,v[18]) ∧
    Td_rules_fields_d(selectₛ(v, fun (i : Fin 12) => i.castAdd 7) ,v[12] ,v[13] ,v[14] ,v[16]) ∧
    Td_aux_control_fields_d(selectₛ(v, fun (i : Fin 12) => i.castAdd 7) ,v[12] ,v[17] ,v[18]) ∧
    Td_start_control_fields_d(selectₛ(v, fun (i : Fin 12) => i.castAdd 7) ,v[12] ,v[17] ,v[18]) ∧
    Td_answer_control_fields_d(selectₛ(v, fun (i : Fin 12) => i.castAdd 7) ,v[12] ,v[18]) ∧
    Tg_digit_control_fields_d(selectₛ(v, fun (i : Fin 12) => i.castAdd 7) ,v[12] ,v[17] ,v[18]) ∧ Cg_rank_exists_d(v[0] ,v[12] ,v[18]) ∧
    tg_index_sat_l(v[4]) ∧ Td_geometry_fields_d(selectₛ(v, fun (i : Fin 12) => i.castAdd 7) ,v[12])⟫

end

noncomputable def td_control0_m : Formula 1 19 := td_control_fields_m Term.bound

theorem td_control0_closed_l : td_control0_m.FreeClosed :=
  td_control_fields_m_freeClosed _ (fun _ => rfl)

theorem Td_game_d.control_record_l (hZFC : M.Models ZFC)
    {p : Tg_params_d M.Domain} {X F L G J B W O Z g σ : M.Domain}
    (game : Td_game_d hZFC p X F L G J B W O Z g)
    (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) p.δ) (root : M.mem p.e p.S)
    (win : Cg_win_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) false p.ω X F J B W σ) :
    ∃ R r, let v : Fin 19 → M.Domain := fun i =>
      [p.ω,p.e,p.a,p.b,p.c,p.δ,p.A,p.S,p.ν,p.E,p.P,p.Q,X,F,L,G,J,σ,R].get i
      Rt_tuple_d v r ∧ Formula.satisfies (⟨v,fun _ => p.ω⟩ : Env M 19) td_control0_m ∧
      Formula.satisfies ((⟨Fin.elim0,fun _ => p.ω⟩ : Env M 0).push r) (rt_record_m td_control0_m .newest) := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨R,control⟩ := game.control_l hZFC win
  let v : Fin 19 → M.Domain := fun i =>
    [p.ω,p.e,p.a,p.b,p.c,p.δ,p.A,p.S,p.ν,p.E,p.P,p.Q,X,F,L,G,J,σ,R].get i
  let ρ : Env M 19 := ⟨v,fun _ => p.ω⟩
  obtain_dep ⟨r,tuple⟩ := rt_tuple_exists_l (ZF.modelsKP hZF) v
  obtain_dep ⟨α,H,rank⟩ := control.rank_l hZF game.setup.omega (ZFC.dc_l I hZFC game.setup.omega)
    game.runs game.payoff win
  have ranked : Formula.satisfies ρ (cg_rank_m (.bound 0) (.bound 12) (.bound 18)) := by
    simp only [cg_rank_m,Formula.satisfies_exists_iff]
    exact ⟨α,H,(cg_rank0_sat_l (ZF.modelsKP hZF) ..).mpr rank⟩
  have indexed : Formula.satisfies ρ (tg_index_m (.bound 4)) := by
    obtain_dep ⟨hc,_⟩ := tg_clock_l hZF game.setup.omega game.setup.empty game.setup.one game.setup.two
      game.setup.three (num_mem_l hZF.1 game.setup.omega (show Num_d 0 p.e from game.setup.empty))
    exact (tg_index_sat_l I hZF.1 ..).mpr fun _ _ _ _ =>
      tg_index_unique_l hZF (game.setup.omega.members_areOrdinals (ZF.modelsKP hZF) p.c hc)
  have rules := game.rules_l hZFC
  have valid : Formula.satisfies ρ td_control0_m := by
    simp only [td_control0_m, td_control_fields_m, tg_control_prefix_l,Formula.satisfies_conj_iff]
    refine_pack ⟨game.setup.tables_l hZFC ρ (.bound 0) (.bound 1) (.bound 5) (.bound 6) (.bound 9) (.bound 10) (.bound 11)
      rfl rfl rfl rfl rfl rfl rfl,(cg_control_sat_l I hZF.1 false ..).mpr control,
      (td_rules_sat_l hZF ρ tg_control_params_l (.bound 12) (.bound 13) (.bound 14) (.bound 16)).mpr rules,
      td_aux_control_l hZF ρ tg_control_params_l (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) _ _ rules control,
      td_start_control_l hZF ρ tg_control_params_l (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) _ _ rules control,
      td_answer_control_l hZFC ρ tg_control_params_l (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17) _ game.setup rules control,
      td_digit_control_l hZF ρ tg_control_params_l (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) _ _ rules
        ((v_transitive_l I game.setup.rank) p.A game.setup.letters) control,ranked,indexed,?_⟩
    simp only [td_geometry_fields_m,Formula.satisfies_conj_iff,woodin_sat_l I hZF.1,v_sat_l I hZF.1,
      Formula.satisfies_mem_iff,tg_low_sat_l hZF]
    exact ⟨woodin,game.setup.rank,game.setup.letters,root,game.setup.low⟩
  exact ⟨R,r,tuple,valid,(rt_record_sat_l hZF.1 _ _ _ td_control0_closed_l).mpr ⟨v,tuple,valid⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
