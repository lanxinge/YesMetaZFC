import YesMetaZFC.SetTheory.LargeCardinal.Demand.Parameters
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawReply
import YesMetaZFC.SetTheory.LargeCardinal.Demand.Setup
import YesMetaZFC.SetTheory.Descriptive.Game.ClosedDeterminacy

/-! # demanding 类型游戏的增长与继续规则

三阶段事件和重置规则复用原实现。继续只读取较早走法的节点长度 j，
要求当前长度为其后继；旧回答元数由 2j+3 计算，超过关系方向保持旧 w 到新 u。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Td_growth_d / td_growth_m (e c A n h κ B) in M using hZF, hZF.1, I :=
  ⟪(esp_eq(n, e) ∧ A ∈ B) ∨ (∃ j v ℓ k τ u,
    ee_test_succ(n, j) ∧ Tg_event_d(c, j, e, h, v) ∧
    td_move_sat_l(v, ℓ, k, τ, u) ∧ τ ∈ κ)⟫

set_predicate Td_continue_d / td_continue0_m (ω e a c δ n h ℓ κ k N U D u) bound in M using hZF, hZF.1, (ZF.modelsKP hZF), I satisfies td_continue0_read_l :=
  ⟪ℓ ∈ n ∧ (∃ v w ℓ₀ j κ₀ u₀ τ T d q l m B V W,
    Tg_event_d(c, ℓ, e, h, v) ∧ td_move_sat_l(v, ℓ₀, j, κ₀, u₀) ∧
    Tg_event_d(c, ℓ, a, h, w) ∧ eb_pair(w, τ, T) ∧
    ee_test_succ(k, j) ∧ Td_arity_d(j, d, q, l, m) ∧
    Formula.satisfies_isLimitOrdinal_iff(τ) ∧ v_sigma_sat_l(τ, B) ∧ tt_constants0_sat_l(τ, B, V) ∧
    tt_pool_sat_l(ω, m, V, W) ∧
    tx_exceeds_sat_l(ω, δ, τ, m, V, W, T, κ, N, U, D, u))⟫

theorem td_continue0_closed_l : td_continue0_m.FreeClosed := td_continue0_m_freeClosed

noncomputable def td_continue_m {d} (ω e a c δ n h ℓ κ k N U D u : Term d) : Formula 1 d :=
  td_continue0_m.bind (fun i => [ω,e,a,c,δ,n,h,ℓ,κ,k,N,U,D,u].get i)

@[simp] theorem td_continue_m_freeClosed {d} (ω e a c δ n h ℓ κ k N U D u : Term d)
    (hw : ω.freeSupport = []) (he : e.freeSupport = []) (ha : a.freeSupport = [])
    (hc : c.freeSupport = []) (hd : δ.freeSupport = []) (hn : n.freeSupport = [])
    (hh : h.freeSupport = []) (hl : ℓ.freeSupport = []) (hκ : κ.freeSupport = [])
    (hk : k.freeSupport = []) (hN : N.freeSupport = []) (hU : U.freeSupport = [])
    (hD : D.freeSupport = []) (hu : u.freeSupport = []) :
    (td_continue_m ω e a c δ n h ℓ κ k N U D u).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr td_continue0_closed_l
  simp only [Fin.forall_fin_succ]
  exact_pack ⟨hw,he,ha,hc,hd,hn,hh,hl,hκ,hk,hN,hU,hD,hu,fun i => Fin.elim0 i⟩

theorem td_continue_sat_l {d} (ρ : Env M d) (ω e a c δ n h ℓ κ k N U D u : Term d) :
    Formula.satisfies ρ (td_continue_m ω e a c δ n h ℓ κ k N U D u) ↔ Td_continue_d hZF
      (ω.eval ρ) (e.eval ρ) (a.eval ρ) (c.eval ρ) (δ.eval ρ) (n.eval ρ) (h.eval ρ) (ℓ.eval ρ)
      (κ.eval ρ) (k.eval ρ) (N.eval ρ) (U.eval ρ) (D.eval ρ) (u.eval ρ) := by
  rw [td_continue_m, Formula.satisfies_bind]
  exact td_continue0_read_l hZF _

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 7.1 的第二方走法：双图节点、域增长、重置和继续

元数由内部 k 加倍确定；节点条件读取固定查询行的字面成员性。
零轮使用原重置高度，非零轮只回指 k 少一的旧轮，不再附加旧游戏的 t 坐标。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Td_aux_slots_d / td_aux0_m (ω₀ e₀ a₀ b₀ c₀ δ₀ A₀ S₀ ν₀ E₀ P₀ Q₀ n h v) bound in M
    using I, hZF, hZF.1, (ZF.modelsKP hZF) satisfies td_aux0_fields_l :=
  ⟪∃ ℓ k κ u d q N m x s B U Du Dw pn pm pp pb ph C V E g₀ g₁ g₂ g₃,
    td_move_sat_l(v, ℓ, k, κ, u) ∧ k ∈ ω₀ ∧ κ ∈ δ₀ ∧ Td_arity_d(k, d, q, N, m) ∧
    Tg_digits_d(c₀ , b₀ , n, A₀ , h, x) ∧
    er_frame_restrict(s, x, k) ∧
    tg_query_request_sat_l(ω₀ , κ, k, s, A₀) ∧
    Td_query_data_d(Q₀ , κ, k, s, A₀ , B, U, Du, Dw, pn, pm, pp, pb, ph) ∧ u ⊆ Du ∧
    tg_ee_data_sat_l(E₀ , κ, q, C, V, E, g₀, g₁, g₂, g₃) ∧ tg_elastic_sat_l(q, N, E, g₀, g₁, g₂, g₃, u) ∧
    pn ∈ u ∧ Td_growth_d(e₀ , c₀ , A₀ , n, h, κ, B) ∧
    ((esp_eq(k, e₀) ∧ Tg_reset_d(ω₀ , e₀ , δ₀ , S₀ , ν₀ , q, N, U, Du, u)) ∨
    (¬ (esp_eq(k, e₀)) ∧ td_continue_sat_l(ω₀ , e₀ , a₀ , c₀ , δ₀ ,
    n, h, ℓ, κ, k, N, U, Du, u)))⟫

noncomputable def Td_aux_fields_d (p : Fin 12 → M.Domain) (n h v : M.Domain) : Prop :=
  Td_aux_slots_d hZF (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) (p 11) n h v

theorem td_aux0_closed_l : td_aux0_m.FreeClosed := td_aux0_m_freeClosed

noncomputable def td_aux_fields_m {d} (p : Fin 12 → Term d) (n h v : Term d) : Formula 1 d :=
  td_aux0_m.bind (tg_move_args_l p n h v)

@[simp] theorem td_aux_fields_m_freeClosed {d} (p : Fin 12 → Term d) (n h v : Term d)
    (hp : ∀ i, (p i).freeSupport = []) (hn : n.freeSupport = []) (hh : h.freeSupport = [])
    (hv : v.freeSupport = []) : (td_aux_fields_m p n h v).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (tg_move_args_closed_l p n h v hp hn hh hv) _).mpr td_aux0_closed_l

theorem td_aux_fields_sat_l {d} (ρ : Env M d) (p : Fin 12 → Term d) (n h v : Term d) :
    Formula.satisfies ρ (td_aux_fields_m p n h v) ↔
      Td_aux_fields_d hZF (fun i => (p i).eval ρ) (n.eval ρ) (h.eval ρ) (v.eval ρ) := by
  exact (Formula.satisfies_bind ρ _ td_aux0_m).trans (td_aux0_fields_l hZF _)

noncomputable def Td_aux_d (p : Tg_params_d M.Domain) (n h v : M.Domain) : Prop :=
  Td_aux_fields_d hZF p.values_l n h v

noncomputable def td_aux_m {d} (p : Tg_params_d (Term d)) (n h v : Term d) : Formula 1 d :=
  td_aux_fields_m p.values_l n h v

theorem td_aux_sat_l {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (n h v : Term d) :
    Formula.satisfies ρ (td_aux_m p n h v) ↔ Td_aux_d hZF (p.map_l (fun t => t.eval ρ)) (n.eval ρ) (h.eval ρ) (v.eval ρ) := by
  simpa only [td_aux_m, Td_aux_d, Tg_params_d.values_map_l] using
    (td_aux_fields_sat_l hZF ρ p.values_l n h v)



@[simp] theorem td_aux_closed_l {d} (p : Tg_params_d (Term d)) (n h v : Term d)
    (hp : p.closed_l) (h0 : n.freeSupport = []) (h1 : h.freeSupport = []) (h2 : v.freeSupport = []) : (td_aux_m p n h v).FreeClosed := by
  simp -implicitDefEqProofs [td_aux_m, p.values_closed_l hp, h0, h1, h2]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 7.1 的第一方回答：原 subtype 与三个固定查询

u 的元数为 2k+2，w 的元数为 2k+3。先删除 u 的高度槽，再由固定
程序读取原 subtype；回答只检查 pending、严格秩界与加二最大序数。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

noncomputable def Td_reply_d (I : kpair_convention_l.Interpretation M)
    (ω q n m κ τ U E Dw u w b z pp pb ph : M.Domain) (σ : Fin 7 → M.Domain) : Prop :=
  M.MemberSubset w Dw ∧ ∃ v, Td_dcp_d I q n E u v ∧
    Ts_subtype_d ω q κ τ m U w b σ z v ∧ M.mem pp w ∧ M.mem pb w ∧ M.mem ph w

section
variable (h₀ : M.Models KP)
local_alias "I₀" => kp_pair_l h₀

set_predicate Td_reply0_fields_d / td_reply0_fields_m (v:23) in M using h₀, h₀.1, I₀ :=
  ⟪v[10] ⊆ v[8] ∧ ∃ x, Td_dcp_d(v[1] ,v[2] ,v[7] ,v[9] ,x) ∧
    ts_subtype_sat_l(v[0] ,v[1] ,v[4] ,v[5] ,v[3] ,v[6] ,v[10] ,v[11] ,v[12] ,x,selectₛ(v, Fin.natAdd 16)) ∧
    v[13] ∈ v[10] ∧ v[14] ∈ v[10] ∧ v[15] ∈ v[10]⟫

end

noncomputable def td_reply0_m : Formula 1 23 := td_reply0_fields_m Term.bound

theorem td_reply0_closed_l : td_reply0_m.FreeClosed :=
  td_reply0_fields_m_freeClosed _ (fun _ => rfl)

noncomputable def td_reply_m {d} (ω q n m κ τ U E Dw u w b z pp pb ph : Term d) (σ : Fin 7 → Term d) : Formula 1 d :=
  td_reply0_m.bind (fun i => [ω,q,n,m,κ,τ,U,E,Dw,u,w,b,z,pp,pb,ph,
    σ 0,σ 1,σ 2,σ 3,σ 4,σ 5,σ 6].get i)

@[simp] theorem td_reply_closed_l {d} (ω q n m κ τ U E Dw u w b z pp pb ph : Term d) (σ : Fin 7 → Term d)
    (hw : ω.freeSupport = []) (hq : q.freeSupport = []) (hn : n.freeSupport = []) (hm : m.freeSupport = [])
    (hk : κ.freeSupport = []) (ht : τ.freeSupport = []) (hU : U.freeSupport = []) (hE : E.freeSupport = [])
    (hD : Dw.freeSupport = []) (hu : u.freeSupport = []) (hv : w.freeSupport = []) (hb : b.freeSupport = [])
    (hz : z.freeSupport = []) (hp : pp.freeSupport = []) (hB : pb.freeSupport = []) (hH : ph.freeSupport = [])
    (hσ : ∀ i, (σ i).freeSupport = []) : (td_reply_m ω q n m κ τ U E Dw u w b z pp pb ph σ).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr td_reply0_closed_l
  simp only [Fin.forall_fin_succ]
  exact_pack ⟨hw,hq,hn,hm,hk,ht,hU,hE,hD,hu,hv,hb,hz,hp,hB,hH,
    hσ 0,hσ 1,hσ 2,hσ 3,hσ 4,hσ 5,hσ 6,fun i => Fin.elim0 i⟩

theorem td_reply_sat_l (hKP : M.Models KP) {d} (ρ : Env M d)
    (ω q n m κ τ U E Dw u w b z pp pb ph : Term d) (σ : Fin 7 → Term d) :
    Formula.satisfies ρ (td_reply_m ω q n m κ τ U E Dw u w b z pp pb ph σ) ↔
      Td_reply_d (kp_pair_l hKP) (ω.eval ρ) (q.eval ρ) (n.eval ρ) (m.eval ρ) (κ.eval ρ) (τ.eval ρ)
        (U.eval ρ) (E.eval ρ) (Dw.eval ρ) (u.eval ρ) (w.eval ρ) (b.eval ρ) (z.eval ρ)
        (pp.eval ρ) (pb.eval ρ) (ph.eval ρ) (fun i => (σ i).eval ρ) := by
  simp only [td_reply_m,Formula.satisfies_bind,td_reply0_m, td_reply0_fields_m,Td_reply_d,Formula.satisfies_conj_iff,
    Formula.satisfies_subset_iff,Formula.satisfies_exists_iff,td_dcp_sat_l (kp_pair_l hKP) hKP.1,
    ts_subtype_sat_l hKP,Formula.satisfies_mem_iff,Definitional.Term.eval_weaken]
  have eq : (fun i : Fin 7 => (Term.bound (Fin.natAdd 16 i) : Term 23).eval
      (Definitional.Env.substitute ρ (fun i => [ω,q,n,m,κ,τ,U,E,Dw,u,w,b,z,pp,pb,ph,
        σ 0,σ 1,σ 2,σ 3,σ 4,σ 5,σ 6].get i))) = (fun i => (σ i).eval ρ) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) i
  rw [eq]
  rfl

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Td_answer_slots_d / td_answer0_m (ω₀ e₀ a₀ b₀ c₀ δ₀ A₀ S₀ ν₀ E₀ P₀ Q₀ n h v) bound in M
    using I, hZF, hZF.1, (ZF.modelsKP hZF) satisfies td_answer0_fields_l :=
  ⟪∃ a ℓ k κ u τ w d q N m B U E g₀ g₁ g₂ g₃ C V Du Dw pn pm pp pb ph b z s₀ s₁ s₂ s₃ s₄ s₅ s₆,
    Tg_event_d(c₀ , n, e₀ , h, a) ∧ td_move_sat_l(a, ℓ, k, κ, u) ∧ eb_pair(v, τ, w) ∧ Td_arity_d(k, d, q, N, m) ∧
    tg_ee_data_sat_l(E₀ , κ, q, B, U, E, g₀, g₁, g₂, g₃) ∧ τ ∈ δ₀ ∧
    tg_query_request_sat_l(ω₀ , τ, k, e₀ , A₀) ∧
    Td_query_data_d(Q₀ , τ, k, e₀ , A₀ , C, V, Du, Dw, pn, pm, pp, pb, ph) ∧
    tg_program_data_sat_l(P₀ , q, b, z, consₛ(s₀,consₛ(s₁,consₛ(s₂,consₛ(s₃,consₛ(s₄,consₛ(s₅,constₛ(1,s₆)))))))) ∧
    td_reply_sat_l(ω₀ , q, N, m, κ, τ, U, E, Dw, u, w, b, z, pp, pb, ph, consₛ(s₀,consₛ(s₁,consₛ(s₂,consₛ(s₃,consₛ(s₄,consₛ(s₅,constₛ(1,s₆))))))))⟫

noncomputable def Td_answer_fields_d (p : Fin 12 → M.Domain) (n h v : M.Domain) : Prop :=
  Td_answer_slots_d hZF (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) (p 11) n h v

theorem td_answer0_closed_l : td_answer0_m.FreeClosed := td_answer0_m_freeClosed

noncomputable def td_answer_fields_m {d} (p : Fin 12 → Term d) (n h v : Term d) : Formula 1 d :=
  td_answer0_m.bind (tg_move_args_l p n h v)

@[simp] theorem td_answer_fields_m_freeClosed {d} (p : Fin 12 → Term d) (n h v : Term d)
    (hp : ∀ i, (p i).freeSupport = []) (hn : n.freeSupport = []) (hh : h.freeSupport = [])
    (hv : v.freeSupport = []) : (td_answer_fields_m p n h v).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (tg_move_args_closed_l p n h v hp hn hh hv) _).mpr td_answer0_closed_l

theorem td_answer_fields_sat_l {d} (ρ : Env M d) (p : Fin 12 → Term d) (n h v : Term d) :
    Formula.satisfies ρ (td_answer_fields_m p n h v) ↔
      Td_answer_fields_d hZF (fun i => (p i).eval ρ) (n.eval ρ) (h.eval ρ) (v.eval ρ) := by
  exact (Formula.satisfies_bind ρ _ td_answer0_m).trans (td_answer0_fields_l hZF _)

noncomputable def Td_answer_d (p : Tg_params_d M.Domain) (n h v : M.Domain) : Prop :=
  Td_answer_fields_d hZF p.values_l n h v

noncomputable def td_answer_m {d} (p : Tg_params_d (Term d)) (n h v : Term d) : Formula 1 d :=
  td_answer_fields_m p.values_l n h v

theorem td_answer_sat_l {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (n h v : Term d) :
    Formula.satisfies ρ (td_answer_m p n h v) ↔ Td_answer_d hZF (p.map_l (fun t => t.eval ρ)) (n.eval ρ) (h.eval ρ) (v.eval ρ) := by
  simpa only [td_answer_m, Td_answer_d, Tg_params_d.values_map_l] using
    (td_answer_fields_sat_l hZF ρ p.values_l n h v)



@[simp] theorem td_answer_closed_l {d} (p : Tg_params_d (Term d)) (n h v : Term d)
    (hp : p.closed_l) (h0 : n.freeSupport = []) (h1 : h.freeSupport = []) (h2 : v.freeSupport = []) : (td_answer_m p n h v).FreeClosed := by
  simp -implicitDefEqProofs [td_answer_m, p.values_closed_l hp, h0, h1, h2]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 双图继续请求与稠密命中的原公式

请求保存原两图、真实实现高度和后续局面的完整合法性。全部条件写成原语言
公式，供地模型内分离实际稠密集；没有外部合法性或公平性谓词。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Td_generic_target_fields_d / td_generic_target_fields_m (p:12 ℓ s k N β a b v₀ w₀ κ C v u) in M
    using I, hZF, hZF.1, (ZF.modelsKP hZF) :=
  ⟪κ ∈ p[5] ∧ v_sat_l(κ, C) ∧
    td_move_sat_l(v, ℓ, k, κ, u) ∧
    (∃ μ Y c H m V P r, ee_test_succ(μ, β) ∧ v_sat_l(μ, Y) ∧
      Smem_d(c, Y, H) ∧ ee_test_succ(m, N) ∧
      tt_constants0_sat_l(κ, C, V) ∧ tt_realized_sat_l(p[0] , c, Y, H, m, r, p[5] , V, P, u) ∧
      esp_entry(p[1] , p[7] , r) ∧ esp_entry(N, β, r) ∧
      td_groups_sat_l(p[0] , p[1] , N, r, a, b) ∧
      (∃ d, Formula.satisfies_isOrdinalAddition_iff(d, k, k) ∧
        ee_test_succ(N, d))) ∧
    (∀ n h z, Tg_digits_d(p[4] , p[3] , n, p[6] , h, z) →
      er_frame_restrict(s, z, k) → ℓ ∈ n →
      Tg_event_d(p[4] , ℓ, p[1] , h, v₀) →
      Tg_event_d(p[4] , ℓ, p[2] , h, w₀) →
      Td_growth_d(p[1] , p[4] , p[6] , n, h, κ, C) →
      td_aux_fields_sat_l(p, n, h, v))⟫

noncomputable def Td_generic_target_d (p : Tg_params_d M.Domain) (ℓ s k N β a b v₀ w₀ κ C v u : M.Domain) : Prop :=
  Td_generic_target_fields_d hZF p.values_l ℓ s k N β a b v₀ w₀ κ C v u

noncomputable def td_generic_target_m {d} (p : Tg_params_d (Term d)) (ℓ s k N β a b v₀ w₀ κ C v u : Term d) : Formula 1 d :=
  td_generic_target_fields_m p.values_l ℓ s k N β a b v₀ w₀ κ C v u

theorem td_generic_target_sat_l {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (ℓ s k N β a b v₀ w₀ κ C v u : Term d) :
    Formula.satisfies ρ (td_generic_target_m p ℓ s k N β a b v₀ w₀ κ C v u) ↔ Td_generic_target_d hZF (p.map_l (fun t => t.eval ρ)) (ℓ.eval ρ) (s.eval ρ) (k.eval ρ) (N.eval ρ) (β.eval ρ) (a.eval ρ) (b.eval ρ) (v₀.eval ρ) (w₀.eval ρ) (κ.eval ρ) (C.eval ρ) (v.eval ρ) (u.eval ρ) := by
  simpa only [td_generic_target_m, Td_generic_target_d, Tg_params_d.values_map_l] using
    (td_generic_target_fields_sat_l hZF ρ p.values_l ℓ s k N β a b v₀ w₀ κ C v u)

noncomputable def td_generic_target0_m : Formula 1 25 :=
  td_generic_target_fields_m (fun i => .bound (i.castAdd 13)) (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17) (.bound 18) (.bound 19) (.bound 20) (.bound 21) (.bound 22) (.bound 23) (.bound 24)

theorem td_generic_target0_closed_l : td_generic_target0_m.FreeClosed := by
  simp -implicitDefEqProofs [td_generic_target0_m]

@[simp] theorem td_generic_target_closed_l {d} (p : Tg_params_d (Term d)) (ℓ s k N β a b v₀ w₀ κ C v u : Term d)
    (hp : p.closed_l) (h0 : ℓ.freeSupport = []) (h1 : s.freeSupport = []) (h2 : k.freeSupport = []) (h3 : N.freeSupport = []) (h4 : β.freeSupport = []) (h5 : a.freeSupport = []) (h6 : b.freeSupport = []) (h7 : v₀.freeSupport = []) (h8 : w₀.freeSupport = []) (h9 : κ.freeSupport = []) (h10 : C.freeSupport = []) (h11 : v.freeSupport = []) (h12 : u.freeSupport = []) : (td_generic_target_m p ℓ s k N β a b v₀ w₀ κ C v u).FreeClosed := by
  simp -implicitDefEqProofs [td_generic_target_m, p.values_closed_l hp, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

set_predicate Td_dense_hit_fields_d / td_dense_hit_fields_m (p:12 ℓ s k N β a b v₀ w₀ E q) in M
    using I, hZF, hZF.1, (ZF.modelsKP hZF) :=
  ⟪∃ κ C v u i, Td_generic_target_fields_d(p, ℓ, s, k, N, β, a, b, v₀, w₀, κ, C, v, u) ∧
    E ∈ i ∧ i ∈ p[0] ∧ esp_entry(i, v, q) ∧ ∀ j y, j ∈ i → esp_entry(j, y, q) → y ∈ C⟫

noncomputable def Td_dense_hit_d (p : Tg_params_d M.Domain) (ℓ s k N β a b v₀ w₀ E q : M.Domain) : Prop :=
  Td_dense_hit_fields_d hZF p.values_l ℓ s k N β a b v₀ w₀ E q

noncomputable def td_dense_hit_m {d} (p : Tg_params_d (Term d)) (ℓ s k N β a b v₀ w₀ E q : Term d) : Formula 1 d :=
  td_dense_hit_fields_m p.values_l ℓ s k N β a b v₀ w₀ E q

theorem td_dense_hit_sat_l {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (ℓ s k N β a b v₀ w₀ E q : Term d) :
    Formula.satisfies ρ (td_dense_hit_m p ℓ s k N β a b v₀ w₀ E q) ↔ Td_dense_hit_d hZF (p.map_l (fun t => t.eval ρ)) (ℓ.eval ρ) (s.eval ρ) (k.eval ρ) (N.eval ρ) (β.eval ρ) (a.eval ρ) (b.eval ρ) (v₀.eval ρ) (w₀.eval ρ) (E.eval ρ) (q.eval ρ) := by
  simpa only [td_dense_hit_m, Td_dense_hit_d, Tg_params_d.values_map_l] using
    (td_dense_hit_fields_sat_l hZF ρ p.values_l ℓ s k N β a b v₀ w₀ E q)

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## demanding 游戏全部内部有限历史的实际检查

三阶段依原时序组合 7.1 的双图规则。空历史通过检查；非空历史只检查最后一步，
此前是否首次违规由独立的有限证据层判断，因而第二方违规后不会重新开局。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Td_step_fields_d / td_step_fields_m (p:12 i h v) in M
    using I, hZF, hZF.1, (ZF.modelsKP hZF) :=
  ⟪∃ n r, n ∈ p[0] ∧ Formula.satisfies_isOrdinalDivision_iff(i, p[4] , n, r) ∧
    ((esp_eq(r, p[1]) ∧ td_aux_fields_sat_l(p, n, h, v)) ∨
     (esp_eq(r, p[2]) ∧ td_answer_fields_sat_l(p, n, h, v)) ∨ (esp_eq(r, p[3]) ∧ v ∈ p[6]))⟫

noncomputable def Td_step_d (p : Tg_params_d M.Domain) (i h v : M.Domain) : Prop :=
  Td_step_fields_d hZF p.values_l i h v

noncomputable def td_step_m {d} (p : Tg_params_d (Term d)) (i h v : Term d) : Formula 1 d :=
  td_step_fields_m p.values_l i h v

theorem td_step_sat_l {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (i h v : Term d) :
    Formula.satisfies ρ (td_step_m p i h v) ↔ Td_step_d hZF (p.map_l (fun t => t.eval ρ)) (i.eval ρ) (h.eval ρ) (v.eval ρ) := by
  simpa only [td_step_m, Td_step_d, Tg_params_d.values_map_l] using
    (td_step_fields_sat_l hZF ρ p.values_l i h v)

@[simp] theorem td_step_closed_l {d} (p : Tg_params_d (Term d)) (i h v : Term d)
    (hp : p.closed_l) (h0 : i.freeSupport = []) (h1 : h.freeSupport = []) (h2 : v.freeSupport = []) : (td_step_m p i h v).FreeClosed := by
  simp -implicitDefEqProofs [td_step_m, p.values_closed_l hp, h0, h1, h2]

theorem td_step_read_l {p : Tg_params_d M.Domain} {i n r h v : M.Domain}
    (hi : M.IsOrdinal i) (hc : M.IsOrdinal p.c) (nonzero : ∃ x, M.mem x p.c)
    (hn : M.mem n p.ω) (div : M.IsOrdinalDivision I i p.c n r) :
    Td_step_d hZF p i h v ↔
      (r = p.e ∧ Td_aux_d hZF p n h v) ∨ (r = p.a ∧ Td_answer_d hZF p n h v) ∨ (r = p.b ∧ M.mem v p.A) := by
  obtain_dep ⟨q, s, _, unique⟩ := ZF.ordinalDivision_existsUnique_pair hZF I hi hc nonzero
  obtain_dep ⟨en, er⟩ := unique n r div
  refine ⟨?_, fun h => ⟨n, r, hn, div, h⟩⟩
  rintro ⟨n', r', _, d', rule⟩
  obtain_dep ⟨en', er'⟩ := unique n' r' d'
  exact (en'.trans en.symm) ▸ (er'.trans er.symm) ▸ rule

set_predicate Td_check_fields_d / td_check_fields_m (p:12 X f) in M
    using I, hZF, hZF.1, (ZF.modelsKP hZF) :=
  ⟪(∀ v ∈ f, ⊥) ∨ ∃ i j h v, j ∈ p[0] ∧ ee_test_succ(j, i) ∧ Fn0_d(j, X, f) ∧
    er_frame_restrict(h, f, i) ∧ esp_entry(i, v, f) ∧ Td_step_fields_d(p, i, h, v)⟫

noncomputable def Td_check_d (p : Tg_params_d M.Domain) (X f : M.Domain) : Prop :=
  Td_check_fields_d hZF p.values_l X f

noncomputable def td_check_m {d} (p : Tg_params_d (Term d)) (X f : Term d) : Formula 1 d :=
  td_check_fields_m p.values_l X f

theorem td_check_sat_l {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (X f : Term d) :
    Formula.satisfies ρ (td_check_m p X f) ↔ Td_check_d hZF (p.map_l (fun t => t.eval ρ)) (X.eval ρ) (f.eval ρ) := by
  simpa only [td_check_m, Td_check_d, Tg_params_d.values_map_l] using
    (td_check_fields_sat_l hZF ρ p.values_l X f)

@[simp] theorem td_check_closed_l {d} (p : Tg_params_d (Term d)) (X f : Term d)
    (hp : p.closed_l) (h0 : X.freeSupport = []) (h1 : f.freeSupport = []) : (td_check_m p X f).FreeClosed := by
  simp -implicitDefEqProofs [td_check_m, p.values_closed_l hp, h0, h1]

/-- 最后一步检查的存在证书由实际追加图唯一确定。 -/
theorem Td_check_d.end_l {p : Tg_params_d M.Domain} {X i h t a : M.Domain}
    (check : Td_check_d hZF p X t) (fn : Fn0_d i X h) (endt : Fseq_end_d I p.ω t h a) :
    Td_step_d hZF p i h a := by
  obtain_dep ⟨m, i', d⟩ := endt
  have eq := d.prefix_sequence.2.2.2.eq hZF.1 (fn0_function_l (ZF.modelsKP hZF) fn).2.1
  subst i'
  rcases check with empty | ⟨k, j, h', a', _, succ, ft, rest, value, step⟩
  · exact (d.last_value.elim fun q hq => empty q hq.2).elim
  · have eq := d.source.2.2.2.eq hZF.1 (fn0_function_l (ZF.modelsKP hZF) ft).2.1
    subst m
    have eq := d.length_successor.predecessor_eq hZF.1 d.prefix_sequence.2.1 succ
    subst k
    have eh := rest.eq hZF.1 d.prefix_restriction
    have ea := d.source.2.2.1.2 i a' a value d.last_value
    exact eh ▸ ea ▸ step

theorem td_check_end_l {p : Tg_params_d M.Domain} {X i j h t a : M.Domain}
    (hj : M.mem j p.ω) (succ : M.SuccessorOf j i) (fn : Fn0_d j X t)
    (fh : Fn0_d i X h) (endt : Fseq_end_d I p.ω t h a) (step : Td_step_d hZF p i h a) :
    Td_check_d hZF p X t := by
  obtain_dep ⟨m, i', d⟩ := endt
  have eq := d.prefix_sequence.2.2.2.eq hZF.1 (fn0_function_l (ZF.modelsKP hZF) fh).2.1
  subst i'
  exact Or.inr ⟨i, j, h, a, hj, succ, fn, d.prefix_restriction, d.last_value, step⟩

noncomputable def Td_histories_d (p : Tg_params_d M.Domain) (X F L : M.Domain) : Prop :=
  Fseq_space_d I p.ω X F ∧ ∀ f, M.mem f L ↔ M.mem f F ∧ Td_check_d hZF p X f

/-- 全体历史与逐步合法集合均存在于原模型中；原公式只使用十二个固定参数。 -/
theorem td_histories_l (p : Tg_params_d M.Domain) {X : M.Domain} (hω : M.IsOmega p.ω) :
    ∃ F L, Td_histories_d hZF p X F L := by
  obtain_dep ⟨F, space⟩ := ZF.fseq_space_exists_l I hZF hω X
  let ρ : Env M 13 := ⟨Fin.cases X (Fin.cases p.Q (Fin.cases p.P (Fin.cases p.E (Fin.cases p.ν
    (Fin.cases p.S (Fin.cases p.A (Fin.cases p.δ (Fin.cases p.c (Fin.cases p.b (Fin.cases p.a
      (Fin.cases p.e (fun _ => p.ω)))))))))))), fun _ => p.ω⟩
  let q : Tg_params_d (Term 14) := ⟨.bound 13, .bound 12, .bound 11, .bound 10, .bound 9, .bound 8,
    .bound 7, .bound 6, .bound 5, .bound 4, .bound 3, .bound 2⟩
  let φ : UnarySchema 13 := {
    code := closedₛ[by
      exact td_check_closed_l q _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl] td_check_m q (.bound 1) .newest }
  obtain_dep ⟨L, sep⟩ := ZF.separation_exists_d hZF φ ρ F
  refine ⟨F, L, space, fun f => (sep f).trans (and_congr Iff.rfl ?_)⟩
  apply (UnarySchema.read_open _ _ ρ f).trans
  exact td_check_sat_l hZF (ρ.push f) q (.bound 1) .newest

end YesMetaZFC.SetTheory.LargeCardinal
