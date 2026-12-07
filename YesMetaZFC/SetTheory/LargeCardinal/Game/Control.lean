import YesMetaZFC.SetTheory.LargeCardinal.Game.RoundNativeScope
import YesMetaZFC.SetTheory.LargeCardinal.Game.CatalogRead
import YesMetaZFC.SetTheory.Descriptive.Game.GameAttemptRank
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 原查询表覆盖全部合法新参数

表在开局前已经取定。这里只反射它的实际全域性，因此新反射层中的新键
也能读取原表项；没有为每轮另选一张语义查询表。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (hZF : M.Models ZF) in
set_predicate Tg_query_total_d / tg_query_total_m (ω e δ Q) in M using hZF, hZF.1 :=
  ⟪∀ κ ∈ δ, ∀ k s t, tg_query_request_sat_l(ω,κ,k,s,t) →
    ∃ x c, rd_quad_sat_l(x,κ,k,s,t) ∧ esp_entry(x,c,Q) ∧ tg_query_packet_sat_l(ω,e,κ,k,s,t,c)⟫

theorem Tg_setup_d.query_total_l (hZFC : M.Models ZFC) {p : Tg_params_d M.Domain} {X : M.Domain}
    (setup : Tg_setup_d hZFC p X) {d} (ρ : Env M d) (ω e δ Q : Term d)
    (hw : ω.eval ρ = p.ω) (he : e.eval ρ = p.e) (hd : δ.eval ρ = p.δ) (hq : Q.eval ρ = p.Q) :
    Formula.satisfies ρ (tg_query_total_m ω e δ Q) := by
  let hZF := ZFC.models_zf_l hZFC
  simp only [tg_query_total_m, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_exists_iff, tg_query_request_sat_l hZF,
    Formula.satisfies_conj_iff, rd_quad_sat_l hZF.1, rd_entry0_sat_l hZF.1,
    tg_query_packet_sat_l hZF, Definitional.Term.eval_weaken, hw, he, hd, hq]
  intro κ hk k s t request
  exact setup.queries.get_l hZFC setup.limit setup.above setup.rank hk request

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 随原策略搬运的有限历史控制记录

三张实际代码表的读取性质、七条走法规则和原策略的合法延伸性质放在同一条
有限公式中。它由已经装配的游戏和 II 的获胜策略构造，不要求新工作模型
满足 ZFC，也不把下一轮的合法性作为递归的额外前提。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

section
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "hKP" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l hKP

set_predicate Tg_tables_d / tg_tables_m (ω e δ E P Q) in M using hZFC, hZF, hKP, hZF.1, I :=
  ⟪((∀ κ ∈ δ, ∀ n ∈ ω, ∀ B U D g h i z,
      Formula.satisfies_isLimitOrdinal_iff(κ) → tg_ee_data_sat_l(E,κ,n,B,U,D,g,h,i,z) →
      ee_language_sat_l(ω,κ,n,B,U,D,g,h,i,z)) ∧
    (∀ n b z s₀ s₁ s₂ s₃ s₄ s₅ s₆, tg_program_data_sat_l(P,n,b,z,consₛ(s₀,consₛ(s₁,consₛ(s₂,consₛ(s₃,consₛ(s₄,consₛ(s₅,constₛ(1,s₆)))))))) →
      ∃ a, ts_program_sat_l(ω,n,b,a,z,consₛ(s₀,consₛ(s₁,consₛ(s₂,consₛ(s₃,consₛ(s₄,consₛ(s₅,constₛ(1,s₆))))))))) ∧
    (∀ n ∈ ω, ∃ b z s₀ s₁ s₂ s₃ s₄ s₅ s₆,
      tg_program_data_sat_l(P,n,b,z,consₛ(s₀,consₛ(s₁,consₛ(s₂,consₛ(s₃,consₛ(s₄,consₛ(s₅,constₛ(1,s₆))))))))) ∧
    (∀ κ ∈ δ, ∀ k s t B U D r m b h q, tg_query_request_sat_l(ω,κ,k,s,t) →
      tg_query_data_sat_l(Q,κ,k,s,t,B,U,D,r,m,b,h,q) →
      ∃ l n, Formula.satisfies_isSuccessor_iff(l,k) ∧ Formula.satisfies_isSuccessor_iff(n,l) ∧
        tg_reply_language_sat_l(ω,e,l,n,κ,B,U,D,r,b,h) ∧ tg_max_query_sat_l(ω,l,n,U,D,m) ∧
        tg_node_query_sat_l(ω,e,n,l,U,D,s,t,k,q) ∧ tg_query_base_sat_l(ω,e,l,n,k,s,t,r,m,b,h,q))) ∧
    Tg_query_total_d(ω,e,δ,Q) ∧ esp_function(E) ∧ esp_function(P)⟫

end

@[simp] theorem tg_tables_closed_l {d} (ω e δ E P Q : Term d)
    (hw : ω.freeSupport = []) (he : e.freeSupport = []) (hd : δ.freeSupport = [])
    (hE : E.freeSupport = []) (hP : P.freeSupport = []) (hQ : Q.freeSupport = []) :
    (tg_tables_m ω e δ E P Q).FreeClosed := by
  simp -implicitDefEqProofs [tg_tables_m, Definitional.Formula.FreeClosed, hw, he, hd, hE, hP, hQ]

theorem Tg_setup_d.tables_l (hZFC : M.Models ZFC) {p : Tg_params_d M.Domain} {X : M.Domain}
    (setup : Tg_setup_d hZFC p X) {d} (ρ : Env M d) (ω e δ E P Q : Term d)
    (hw : ω.eval ρ = p.ω) (he : e.eval ρ = p.e) (hd : δ.eval ρ = p.δ)
    (hE : E.eval ρ = p.E) (hP : P.eval ρ = p.P) (hQ : Q.eval ρ = p.Q) :
    Formula.satisfies ρ (tg_tables_m ω e δ E P Q) := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  simp only [tg_tables_m, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_isLimitOrdinal_iff, Formula.satisfies_isSuccessor_iff,
    tg_ee_data_sat_l hZF.1, ee_language_sat_l hZFC, tg_program_data_sat_l hZF.1,
    ts_program_sat_l hZF, tg_query_request_sat_l hZF, tg_query_data_sat_l hZF.1,
    tg_reply_language_sat_l hZF, tg_max_query_sat_l I (ZF.modelsKP hZF),
    tg_node_query_sat_l I (ZF.modelsKP hZF), tg_query_base_sat_l I (ZF.modelsKP hZF),
    Formula.satisfies_isFunction_iff I hZF.1,
    Definitional.Term.eval_weaken, hw, he, hd, hE, hP, hQ]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, setup.query_total_l hZFC ρ ω e δ Q hw he hd hQ,
    setup.elastic.elim (fun _ h => (fn0_function_l (ZF.modelsKP hZF) h.2.1).1),
    setup.programs.elim (fun _ h => (fn0_function_l (ZF.modelsKP hZF) h.2.1.1).1)⟩
  · intro κ hk n hn B U D g h i z limit row
    exact setup.elastic.elim fun _ table => table.read_l hZFC hk hn limit row
  · intro n b z s₀ s₁ s₂ s₃ s₄ s₅ s₆ row
    obtain_dep ⟨H, _, table, _⟩ := setup.programs
    obtain_dep ⟨a, prog⟩ := table.read_l hZFC row
    refine ⟨a, Eq.mp ?_ prog⟩
    congr 1
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))) i
  · intro n hn
    obtain_dep ⟨H, _, table, _⟩ := setup.programs
    obtain_dep ⟨b, z, σ, _, row, _⟩ := table.get_l hZFC hn
    have eq : Fin.cases (σ 0) (Fin.cases (σ 1) (Fin.cases (σ 2) (Fin.cases (σ 3)
        (Fin.cases (σ 4) (Fin.cases (σ 5) (fun _ => σ 6)))))) = σ := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) i
    exact_pack ⟨b, z, σ 0, σ 1, σ 2, σ 3, σ 4, σ 5, σ 6, eq.symm ▸ row⟩
  · intro κ hk k s t B U D r m b h q request row
    obtain_dep ⟨l, n, hl, hn, lang, max, node, base⟩ := setup.queries.read_l hZFC hk request row
    exact_pack ⟨l, n, hl, hn, lang, max, node, ((tg_query_row_sat_l I (ZF.modelsKP hZF) _).mp base).1⟩

/-- 记录依次保存十二个原参数、走法全集及五个控制集合。 -/
noncomputable def tg_control_params_d {α : Type u} (v : Fin 19 → α) : Tg_params_d α :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11⟩

structure Tg_rules_d (hZF : M.Models ZF) (p : Tg_params_d M.Domain) (X F L J : M.Domain) : Prop where
  omega : M.IsOmega p.ω
  empty : ∀ x, ¬ M.mem x p.e
  one : M.SuccessorOf p.a p.e
  two : M.SuccessorOf p.b p.a
  three : M.SuccessorOf p.c p.b
  woodin : Woodin_d (kp_pair_l (ZF.modelsKP hZF)) p.δ
  rank : V_d (kp_pair_l (ZF.modelsKP hZF)) p.δ X
  letters : M.mem p.A X
  root : M.mem p.e p.S
  low : Tg_low_d hZF p.ω p.e p.δ p.S p.ν
  checks : ∀ h, M.mem h L ↔ M.mem h F ∧ Tg_check_d hZF p X h
  owner : Tg_owner_d hZF p.ω p.c p.a p.b J

section
variable (hZF : M.Models ZF)

set_predicate Tg_rules_fields_d / tg_rules_fields_m (p:12 X F L J) in M
    using hZF, hZF.1, (kp_pair_l (ZF.modelsKP hZF)) :=
  ⟪esp_omega(p[0]) ∧ (∀ x ∈ p[1] , ⊥) ∧ ee_test_succ(p[2] , p[1]) ∧ ee_test_succ(p[3] , p[2]) ∧ ee_test_succ(p[4] , p[3]) ∧
    woodin_sat_l(p[5]) ∧ v_sat_l(p[5] , X) ∧ p[6] ∈ X ∧ p[1] ∈ p[7] ∧
    tg_low_sat_l(p[0] , p[1] , p[5] , p[7] , p[8]) ∧
    (∀ h, h ∈ L ↔ h ∈ F ∧ Tg_check_fields_d(p, X, h)) ∧
    ∀ i, i ∈ J ↔ i ∈ p[0] ∧ ∃ n r, n ∈ p[0] ∧ Formula.satisfies_isOrdinalDivision_iff(i, p[4] , n, r) ∧
      (esp_eq(r, p[2]) ∨ esp_eq(r, p[3]) ∧ gm_even_sat_l(p[0] , n))⟫

end

noncomputable def tg_rules_m {d} (p : Tg_params_d (Term d)) (X F L J : Term d) : Formula 1 d :=
  tg_rules_fields_m p.values_l X F L J

@[simp] theorem tg_rules_closed_l {d} (p : Tg_params_d (Term d)) (X F L J : Term d)
    (hp : p.closed_l) (hX : X.freeSupport = []) (hF : F.freeSupport = [])
    (hL : L.freeSupport = []) (hJ : J.freeSupport = []) : (tg_rules_m p X F L J).FreeClosed := by
  simp -implicitDefEqProofs [tg_rules_m, p.values_closed_l hp, hX, hF, hL, hJ]

theorem tg_rules_sat_l (hZF : M.Models ZF) {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (X F L J : Term d) :
    Formula.satisfies ρ (tg_rules_m p X F L J) ↔ Tg_rules_d hZF (p.map_l (fun t => t.eval ρ))
      (X.eval ρ) (F.eval ρ) (L.eval ρ) (J.eval ρ) := by
  rw [tg_rules_m, tg_rules_fields_sat_l hZF]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩,
    fun h => ⟨h.omega, h.empty, h.one, h.two, h.three, h.woodin, h.rank, h.letters, h.root, h.low, h.checks, h.owner⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
