import YesMetaZFC.SetTheory.LargeCardinal.Game.CatalogRead
import YesMetaZFC.SetTheory.LargeCardinal.Game.DigitsImage
import YesMetaZFC.Model.SetTheory.Types.SubtypeReflect
import YesMetaZFC.Model.SetTheory.Types.DropEmbedding
import YesMetaZFC.Model.SetTheory.Relations.NativeSmemSlice
import YesMetaZFC.Model.SetTheory.Relations.OmegaCut

/-! # 辅助类型游戏的固定参数

十二个参数分别是内部时钟、树和字母表、重置高度及三张实际代码表。
参数记录只组织已构造的数据；有限历史仍以模型自己的函数图表示。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u v

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
structure Tg_params_d (α : Type u) where
  ω : α
  e : α
  a : α
  b : α
  c : α
  δ : α
  A : α
  S : α
  ν : α
  E : α
  P : α
  Q : α

noncomputable def Tg_params_d.map_l {α : Type u} {β : Type v} (p : Tg_params_d α) (f : α → β) : Tg_params_d β :=
  ⟨f p.ω, f p.e, f p.a, f p.b, f p.c, f p.δ, f p.A, f p.S, f p.ν, f p.E, f p.P, f p.Q⟩

/-- 游戏记录的字段顺序与原公式的十二个参数槽一致。 -/
noncomputable def Tg_params_d.values_l {α : Type u} (p : Tg_params_d α) : Fin 12 → α :=
  fun i => [p.ω, p.e, p.a, p.b, p.c, p.δ, p.A, p.S, p.ν, p.E, p.P, p.Q].get i

theorem Tg_params_d.values_map_l {α : Type u} {β : Type v} (p : Tg_params_d α) (f : α → β) :
    (p.map_l f).values_l = fun i => f (p.values_l i) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))) i

/-- 十二个游戏参数之后依次代入时刻、历史和当前值。 -/
noncomputable def tg_move_args_l {α : Type u} (p : Fin 12 → α) (n h v : α) (i : Fin 15) : α :=
  [p 0,p 1,p 2,p 3,p 4,p 5,p 6,p 7,p 8,p 9,p 10,p 11,n,h,v].get i

theorem tg_move_args_closed_l {d} (p : Fin 12 → Term d) (n h v : Term d)
    (hp : ∀ i, (p i).freeSupport = []) (hn : n.freeSupport = []) (hh : h.freeSupport = [])
    (hv : v.freeSupport = []) : ∀ i, (tg_move_args_l p n h v i).freeSupport = [] := by
  simp only [Fin.forall_fin_succ]
  exact_pack ⟨hp 0,hp 1,hp 2,hp 3,hp 4,hp 5,hp 6,hp 7,hp 8,hp 9,hp 10,hp 11,hn,hh,hv,fun i => i.elim0⟩

noncomputable def Tg_params_d.closed_l {d} (p : Tg_params_d (Term d)) : Prop :=
  p.ω.freeSupport = [] ∧ p.e.freeSupport = [] ∧ p.a.freeSupport = [] ∧ p.b.freeSupport = [] ∧
  p.c.freeSupport = [] ∧ p.δ.freeSupport = [] ∧ p.A.freeSupport = [] ∧ p.S.freeSupport = [] ∧
  p.ν.freeSupport = [] ∧ p.E.freeSupport = [] ∧ p.P.freeSupport = [] ∧ p.Q.freeSupport = []

/-- 记录的闭合性逐字段传给统一有限行。 -/
theorem Tg_params_d.values_closed_l {d} (p : Tg_params_d (Term d)) (h : p.closed_l) :
    ∀ i, (p.values_l i).freeSupport = [] := by
  rcases h with ⟨hω, he, ha, hb, hc, hδ, hA, hS, hν, hE, hP, hQ⟩
  exact Fin.cases hω (Fin.cases he (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hδ (Fin.cases hA (Fin.cases hS (Fin.cases hν (Fin.cases hE (Fin.cases hP (Fin.cases hQ (fun i => i.elim0))))))))))))

@[simp] theorem Tg_params_d.weaken_closed_l {d} (p : Tg_params_d (Term d)) (h : p.closed_l) :
    (p.map_l Term.weaken).closed_l := by
  simpa only [Tg_params_d.closed_l, Tg_params_d.map_l, Definitional.Term.freeSupport_weaken] using h

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 规则 (4)–(6)：域增长、重置与较早轮的继续

较早轮通过三阶段历史中的原位置读取。继续分支明确要求 tℓ=pred(t)，
并按原方向检查新 u 超过旧 w；重置分支要求原树和固定低不可分辨点的完整类型。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Tg_reset_d / tg_reset_m (ω e δ S ν l n U D u) in M using hZF, hZF.1, (ZF.modelsKP hZF), I :=
  ⟪∃ η Y c R s,
    ee_test_succ(η, ν) ∧ v_sat_l(η, Y) ∧
    Smem_d(c, Y, R) ∧
    tt_realized_sat_l(ω, c, Y, R, n, s, δ, U, D, u) ∧
    esp_entry(e, S, s) ∧ esp_entry(l, ν, s)⟫

set_predicate Tg_growth_d / tg_growth_m (e c A n h κ B) in M using hZF, hZF.1, I :=
  ⟪(esp_eq(n, e) ∧ A ∈ B) ∨ (∃ j a ℓ t τ u,
    ee_test_succ(n, j) ∧ Tg_event_d(c, j, e, h, a) ∧
    Tg_aux_data_d(a, ℓ, t, τ, u) ∧ τ ∈ κ)⟫

set_predicate Tg_continue_d / tg_continue0_m (ω e a c δ n h ℓ t κ k N U D u) bound in M using I, hZF, hZF.1, (ZF.modelsKP hZF) satisfies tg_continue0_read_l :=
  ⟪ℓ ∈ n ∧
    (∃ v w ℓ₀ t₀ κ₀ u₀ τ T j l m B V W,
    Tg_event_d(c, ℓ, e, h, v) ∧ Tg_aux_data_d(v, ℓ₀, t₀, κ₀, u₀) ∧
    Tg_event_d(c, ℓ, a, h, w) ∧ eb_pair(w, τ, T) ∧
    Fn0_d(j, ω, t₀) ∧ ee_test_succ(k, j) ∧
    er_frame_restrict(t₀, t, j) ∧
    ee_test_succ(l, j) ∧ ee_test_succ(m, l) ∧ Formula.satisfies_isLimitOrdinal_iff(τ) ∧
    v_sigma_sat_l(τ, B) ∧ tt_constants0_sat_l(τ, B, V) ∧ tt_pool_sat_l(ω, m, V, W) ∧
    tx_exceeds_sat_l(ω, δ, τ, m, V, W, T, κ, N, U, D, u))⟫

theorem tg_continue0_closed_l : tg_continue0_m.FreeClosed := tg_continue0_m_freeClosed

noncomputable def tg_continue_m {d} (ω e a c δ n h ℓ t κ k N U D u : Term d) : Formula 1 d :=
  tg_continue0_m.bind (fun i => [ω, e, a, c, δ, n, h, ℓ, t, κ, k, N, U, D, u].get i)

@[simp] theorem tg_continue_m_freeClosed {d} (ω e a c δ n h ℓ t κ k N U D u : Term d)
    (hw : ω.freeSupport = []) (he : e.freeSupport = []) (ha : a.freeSupport = [])
    (hc : c.freeSupport = []) (hd : δ.freeSupport = []) (hn : n.freeSupport = [])
    (hh : h.freeSupport = []) (hl : ℓ.freeSupport = []) (ht : t.freeSupport = [])
    (hk : κ.freeSupport = []) (hj : k.freeSupport = []) (hN : N.freeSupport = [])
    (hU : U.freeSupport = []) (hD : D.freeSupport = []) (hu : u.freeSupport = []) :
    (tg_continue_m ω e a c δ n h ℓ t κ k N U D u).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr tg_continue0_closed_l
  simp only [Fin.forall_fin_succ]
  exact_pack ⟨hw, he, ha, hc, hd, hn, hh, hl, ht, hk, hj, hN, hU, hD, hu, fun i => Fin.elim0 i⟩

theorem tg_continue_sat_l {d} (ρ : Env M d) (ω e a c δ n h ℓ t κ k N U D u : Term d) :
    Formula.satisfies ρ (tg_continue_m ω e a c δ n h ℓ t κ k N U D u) ↔ Tg_continue_d hZF
      (ω.eval ρ) (e.eval ρ) (a.eval ρ) (c.eval ρ) (δ.eval ρ) (n.eval ρ) (h.eval ρ) (ℓ.eval ρ) (t.eval ρ)
      (κ.eval ρ) (k.eval ρ) (N.eval ρ) (U.eval ρ) (D.eval ρ) (u.eval ρ) := by
  rw [tg_continue_m, Formula.satisfies_bind]
  exact tg_continue0_read_l hZF _

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 第二方辅助走法：原规则 (2)–(6)

节点常量取自已经落下的实数前缀。dcp 弹性和节点条件均检查固定查询的
字面成员性；末位最大序数没有作为新规则加入，而留给原刚性引理推导。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Tg_aux_slots_d / tg_aux0_m (ω₀ e₀ a₀ b₀ c₀ δ₀ A₀ S₀ ν₀ E₀ P₀ Q₀ n h v) bound in M
    using I, hZF, hZF.1, (ZF.modelsKP hZF) satisfies tg_aux0_fields_l :=
  ⟪∃ ℓ t κ u k l N x s B U D r m b q f C V W g₀ g₁ g₂ g₃,
    Tg_aux_data_d(v, ℓ, t, κ, u) ∧ κ ∈ δ₀ ∧ Fn0_d(k, ω₀ , t) ∧
    ee_test_succ(l, k) ∧ ee_test_succ(N, l) ∧
    Tg_digits_d(c₀ , b₀ , n, A₀ , h, x) ∧
    er_frame_restrict(s, x, k) ∧ tg_query_request_sat_l(ω₀ , κ, k, s, t) ∧
    Tg_query_data_d(Q₀ , κ, k, s, t, B, U, D, r, m, b, q, f) ∧ u ⊆ D ∧
    tg_ee_data_sat_l(E₀ , κ, l, C, V, W, g₀, g₁, g₂, g₃) ∧ tg_elastic_sat_l(l, N, W, g₀, g₁, g₂, g₃, u) ∧ f ∈ u ∧
    Tg_growth_d(e₀ , c₀ , A₀ , n, h, κ, B) ∧
    ((esp_eq(t, e₀) ∧ Tg_reset_d(ω₀ , e₀ , δ₀ , S₀ , ν₀ , l, N, U, D, u)) ∨
    (¬ (esp_eq(t, e₀)) ∧ tg_continue_sat_l(ω₀ , e₀ , a₀ , c₀ , δ₀ ,
    n, h, ℓ, t, κ, k, N, U, D, u)))⟫

noncomputable def Tg_aux_fields_d (p : Fin 12 → M.Domain) (n h v : M.Domain) : Prop :=
  Tg_aux_slots_d hZF (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) (p 11) n h v

theorem tg_aux0_closed_l : tg_aux0_m.FreeClosed := tg_aux0_m_freeClosed

noncomputable def tg_aux_fields_m {d} (p : Fin 12 → Term d) (n h v : Term d) : Formula 1 d :=
  tg_aux0_m.bind (tg_move_args_l p n h v)

@[simp] theorem tg_aux_fields_m_freeClosed {d} (p : Fin 12 → Term d) (n h v : Term d)
    (hp : ∀ i, (p i).freeSupport = []) (hn : n.freeSupport = []) (hh : h.freeSupport = [])
    (hv : v.freeSupport = []) : (tg_aux_fields_m p n h v).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (tg_move_args_closed_l p n h v hp hn hh hv) _).mpr tg_aux0_closed_l

theorem tg_aux_fields_sat_l {d} (ρ : Env M d) (p : Fin 12 → Term d) (n h v : Term d) :
    Formula.satisfies ρ (tg_aux_fields_m p n h v) ↔
      Tg_aux_fields_d hZF (fun i => (p i).eval ρ) (n.eval ρ) (h.eval ρ) (v.eval ρ) := by
  exact (Formula.satisfies_bind ρ _ tg_aux0_m).trans (tg_aux0_fields_l hZF _)

noncomputable def Tg_aux_d (p : Tg_params_d M.Domain) (n h v : M.Domain) : Prop :=
  Tg_aux_fields_d hZF p.values_l n h v

noncomputable def tg_aux_m {d} (p : Tg_params_d (Term d)) (n h v : Term d) : Formula 1 d :=
  tg_aux_fields_m p.values_l n h v

theorem tg_aux_sat_l {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (n h v : Term d) :
    Formula.satisfies ρ (tg_aux_m p n h v) ↔ Tg_aux_d hZF (p.map_l (fun t => t.eval ρ)) (n.eval ρ) (h.eval ρ) (v.eval ρ) := by
  simpa only [tg_aux_m, Tg_aux_d, Tg_params_d.values_map_l] using
    (tg_aux_fields_sat_l hZF ρ p.values_l n h v)



@[simp] theorem tg_aux_closed_l {d} (p : Tg_params_d (Term d)) (n h v : Term d)
    (hp : p.closed_l) (h0 : n.freeSupport = []) (h1 : h.freeSupport = []) (h2 : v.freeSupport = []) : (tg_aux_m p n h v).FreeClosed := by
  simp -implicitDefEqProofs [tg_aux_m, p.values_closed_l hp, h0, h1, h2]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 玩家 I 的回答：原规则 (7) 及唯一新增的空根条件

回答读取固定的子类型程序、源 dcp 查询域及目标端点查询。这里没有把
可实现性列为额外规则；原定义的子类型查询为真时，已有读取定理自行恢复实际实现。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

section
variable (h₀ : M.Models KP)
local_alias "I₀" => kp_pair_l h₀

set_predicate Tg_reply0_fields_d / tg_reply0_fields_m (v:22) in M using h₀, h₀.1, I₀ :=
  ⟪v[9] ⊆ v[7] ∧ ∃ x, Td_dcp_d(v[1] ,v[2] ,v[6] ,v[8] ,x) ∧
    ts_subtype_sat_l(v[0] ,v[1] ,v[3] ,v[4] ,v[2] ,v[5] ,v[9] ,v[10] ,v[11] ,x,selectₛ(v, Fin.natAdd 15)) ∧
    v[12] ∈ v[9] ∧ v[13] ∈ v[9] ∧ v[14] ∈ v[9]⟫

end

noncomputable def tg_reply0_m : Formula 1 22 := tg_reply0_fields_m Term.bound

theorem tg_reply0_closed_l : tg_reply0_m.FreeClosed :=
  tg_reply0_fields_m_freeClosed _ (fun _ => rfl)

noncomputable def tg_reply_m {d} (ω l n κ τ U D W u w b z r q h : Term d) (σ : Fin 7 → Term d) : Formula 1 d :=
  tg_reply0_m.bind (fun i => [ω, l, n, κ, τ, U, D, W, u, w, b, z, r, q, h,
    σ 0, σ 1, σ 2, σ 3, σ 4, σ 5, σ 6].get i)

@[simp] theorem tg_reply_closed_l {d} (ω l n κ τ U D W u w b z r q h : Term d) (σ : Fin 7 → Term d)
    (hw : ω.freeSupport = []) (hl : l.freeSupport = []) (hn : n.freeSupport = []) (hk : κ.freeSupport = [])
    (ht : τ.freeSupport = []) (hU : U.freeSupport = []) (hD : D.freeSupport = []) (hW : W.freeSupport = [])
    (hu : u.freeSupport = []) (hv : w.freeSupport = []) (hb : b.freeSupport = []) (hz : z.freeSupport = [])
    (hr : r.freeSupport = []) (hq : q.freeSupport = []) (hh : h.freeSupport = []) (hσ : ∀ j, (σ j).freeSupport = []) :
    (tg_reply_m ω l n κ τ U D W u w b z r q h σ).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr tg_reply0_closed_l
  simp only [Fin.forall_fin_succ]
  exact_pack ⟨hw, hl, hn, hk, ht, hU, hD, hW, hu, hv, hb, hz, hr, hq, hh,
    hσ 0, hσ 1, hσ 2, hσ 3, hσ 4, hσ 5, hσ 6, fun i => Fin.elim0 i⟩

section ReplyRead
variable (hKP : M.Models KP)
local_alias "J" => kp_pair_l hKP

theorem tg_reply_sat_l {d} (ρ : Env M d) (ω l n κ τ U D W u w b z r q h : Term d) (σ : Fin 7 → Term d) :
    Formula.satisfies ρ (tg_reply_m ω l n κ τ U D W u w b z r q h σ) ↔ Tg_reply_d J
      (ω.eval ρ) (l.eval ρ) (n.eval ρ) (κ.eval ρ) (τ.eval ρ) (U.eval ρ) (D.eval ρ) (W.eval ρ)
      (u.eval ρ) (w.eval ρ) (b.eval ρ) (fun j => (σ j).eval ρ) (z.eval ρ) ⟨r.eval ρ, q.eval ρ, h.eval ρ⟩ := by
  simp only [tg_reply_m, Formula.satisfies_bind, tg_reply0_m, tg_reply0_fields_m, Tg_reply_d,
    Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
    Formula.satisfies_exists_iff, td_dcp_sat_l J hKP.1, ts_subtype_sat_l hKP,
    Formula.satisfies_mem_iff, Definitional.Term.eval_weaken]
  have eq : (fun i : Fin 7 => (Term.bound (Fin.natAdd 15 i) : Term 22).eval
      (Definitional.Env.substitute ρ (fun i => [ω, l, n, κ, τ, U, D, W, u, w, b, z, r, q, h,
        σ 0, σ 1, σ 2, σ 3, σ 4, σ 5, σ 6].get i))) = (fun i => (σ i).eval ρ) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) i
  rw [eq]
  rfl
end ReplyRead

set_predicate Tg_answer_slots_d / tg_answer0_m (ω₀ e₀ a₀ b₀ c₀ δ₀ A₀ S₀ ν₀ E₀ P₀ Q₀ n h v) bound in M
    using I, hZF, hZF.1, (ZF.modelsKP hZF) satisfies tg_answer0_fields_l :=
  ⟪∃ a ℓ t κ u τ w k l N B U D g₀ g₁ g₂ g₃ C V W r m q f j b z s₀ s₁ s₂ s₃ s₄ s₅ s₆,
    Tg_event_d(c₀ , n, e₀ , h, a) ∧ Tg_aux_data_d(a, ℓ, t, κ, u) ∧ eb_pair(v, τ, w) ∧
    Fn0_d(k, ω₀ , t) ∧ ee_test_succ(l, k) ∧ ee_test_succ(N, l) ∧
    tg_ee_data_sat_l(E₀ , κ, l, B, U, D, g₀, g₁, g₂, g₃) ∧ τ ∈ δ₀ ∧
    tg_query_request_sat_l(ω₀ , τ, k, e₀ , e₀) ∧ Tg_query_data_d(Q₀ , τ, k, e₀ , e₀ , C, V, W, r, m, q, f, j) ∧
    tg_program_data_sat_l(P₀ , l, b, z, consₛ(s₀,consₛ(s₁,consₛ(s₂,consₛ(s₃,consₛ(s₄,consₛ(s₅,constₛ(1,s₆)))))))) ∧
    tg_reply_sat_l(ω₀ , l, N, κ, τ, U, D, W, u, w, b, z, r, q, f, consₛ(s₀,consₛ(s₁,consₛ(s₂,consₛ(s₃,consₛ(s₄,consₛ(s₅,constₛ(1,s₆))))))))⟫

noncomputable def Tg_answer_fields_d (p : Fin 12 → M.Domain) (n h v : M.Domain) : Prop :=
  Tg_answer_slots_d hZF (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) (p 11) n h v

theorem tg_answer0_closed_l : tg_answer0_m.FreeClosed := tg_answer0_m_freeClosed

noncomputable def tg_answer_fields_m {d} (p : Fin 12 → Term d) (n h v : Term d) : Formula 1 d :=
  tg_answer0_m.bind (tg_move_args_l p n h v)

@[simp] theorem tg_answer_fields_m_freeClosed {d} (p : Fin 12 → Term d) (n h v : Term d)
    (hp : ∀ i, (p i).freeSupport = []) (hn : n.freeSupport = []) (hh : h.freeSupport = [])
    (hv : v.freeSupport = []) : (tg_answer_fields_m p n h v).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (tg_move_args_closed_l p n h v hp hn hh hv) _).mpr tg_answer0_closed_l

theorem tg_answer_fields_sat_l {d} (ρ : Env M d) (p : Fin 12 → Term d) (n h v : Term d) :
    Formula.satisfies ρ (tg_answer_fields_m p n h v) ↔
      Tg_answer_fields_d hZF (fun i => (p i).eval ρ) (n.eval ρ) (h.eval ρ) (v.eval ρ) := by
  exact (Formula.satisfies_bind ρ _ tg_answer0_m).trans (tg_answer0_fields_l hZF _)

noncomputable def Tg_answer_d (p : Tg_params_d M.Domain) (n h v : M.Domain) : Prop :=
  Tg_answer_fields_d hZF p.values_l n h v

noncomputable def tg_answer_m {d} (p : Tg_params_d (Term d)) (n h v : Term d) : Formula 1 d :=
  tg_answer_fields_m p.values_l n h v

theorem tg_answer_sat_l {d} (ρ : Env M d) (p : Tg_params_d (Term d)) (n h v : Term d) :
    Formula.satisfies ρ (tg_answer_m p n h v) ↔ Tg_answer_d hZF (p.map_l (fun t => t.eval ρ)) (n.eval ρ) (h.eval ρ) (v.eval ρ) := by
  simpa only [tg_answer_m, Tg_answer_d, Tg_params_d.values_map_l] using
    (tg_answer_fields_sat_l hZF ρ p.values_l n h v)



@[simp] theorem tg_answer_closed_l {d} (p : Tg_params_d (Term d)) (n h v : Term d)
    (hp : p.closed_l) (h0 : n.freeSupport = []) (h1 : h.freeSupport = []) (h2 : v.freeSupport = []) : (tg_answer_m p n h v).FreeClosed := by
  simp -implicitDefEqProofs [tg_answer_m, p.values_closed_l hp, h0, h1, h2]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 规则 (7) 从证书层读取为实际回答

原 dcp 由传递性和配对闭包绝对读取，子类型沿原存在见证向上读取。
所得回答仍是相同类型集合和相同查询码的字面成员判断。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hKP : M.Models KP) {X : M.Domain} (hX : M.TransitiveSet X)
  (nx : Nonempty {x // M.mem x X})
  (pair : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)
local_alias "N" => rt_model_l X nx
include hX pair

theorem tg_reply_source_l {d} (ρ : Env N d) (ω l n κ τ U D W u w b z r q h : Term d) (σ : Fin 7 → Term d)
    (valid : Formula.satisfies ρ (tg_reply_m ω l n κ τ U D W u w b z r q h σ)) :
    Tg_reply_d (kp_pair_l hKP) (ω.eval ρ).val (l.eval ρ).val (n.eval ρ).val (κ.eval ρ).val (τ.eval ρ).val
      (U.eval ρ).val (D.eval ρ).val (W.eval ρ).val (u.eval ρ).val (w.eval ρ).val (b.eval ρ).val
      (fun i => (σ i).eval ρ |>.val) (z.eval ρ).val ⟨(r.eval ρ).val, (q.eval ρ).val, (h.eval ρ).val⟩ := by
  let ε := Definitional.Env.substitute ρ (fun i => [ω, l, n, κ, τ, U, D, W, u, w, b, z, r, q, h,
    σ 0, σ 1, σ 2, σ 3, σ 4, σ 5, σ 6].get i)
  let s (i : Fin 7) : Term 22 := .bound (Fin.natAdd 15 i)
  simp only [tg_reply_m, Formula.satisfies_bind, tg_reply0_m, tg_reply0_fields_m, Formula.satisfies_conj_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_subset_iff,
    Formula.satisfies_mem_iff, Definitional.Term.eval_weaken] at valid
  obtain_dep ⟨sub, v, drop, code, root, bound, height⟩ := valid
  have subset : M.MemberSubset (w.eval ρ).val (W.eval ρ).val :=
    fun x hx => sub ⟨x, hX (w.eval ρ).val (w.eval ρ).property x hx⟩ hx
  have drop := (td_dcp_source_l hKP.1 (KP.exists_pair hKP) hX nx pair _ _ _ _ _ _).mp drop
  have code := ts_subtype_source_l hKP hX nx _ _ _ _ _ _ _ _ _ _ _ _ code
  simp only [Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at drop code
  have eq : (fun i => (s i).eval ε |>.val) = (fun i => (σ i).eval ρ |>.val) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) i
  have code : Ts_subtype_d (ω.eval ρ).val (l.eval ρ).val (κ.eval ρ).val (τ.eval ρ).val
      (n.eval ρ).val (U.eval ρ).val (w.eval ρ).val (b.eval ρ).val (fun i => (s i).eval ε |>.val)
      (z.eval ρ).val v.val := code
  exact_pack ⟨subset, v.val, drop, eq ▸ code, root, bound, height⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 完整回答沿同一个代表池进入实际原后继

完整值域与前驱图先搬运配对闭包，再搬运规则 (7) 的全部量词。
目标在自己的原关系中读出完整回答，不对原载体增加传递性或外部良基性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

/-- 请求的元数、临界点、两份域、类型及完整程序对应回答的同一批坐标。 -/
noncomputable def Tg_reply_link_d {α β : Type u} (r : α → β → Prop) (v : Fin 46 → α) (p : Fin 22 → β) : Prop :=
  ∀ i : Fin 16, r (v ([0,27,28,24,30,31,25,36,37,38,39,40,41,42,43,44].get i))
    (p ([0,1,2,3,5,6,8,10,11,15,16,17,18,19,20,21].get i))

theorem tg_reply_raw_image_l {N R P S Γ t : M.Domain}
    (nx : ∃ x, M.mem x N) (ny : ∃ y, M.mem y P)
    (hP : (smdl_structure_l I (R := S) ny).Models KP)
    (B : (smdl_structure_l I (R := R) nx).Domain)
    (H : (smdl_structure_l I (R := S) ny).Domain)
    (pair : ∀ a b, (smdl_structure_l I (R := R) nx).mem a B →
      (smdl_structure_l I (R := R) nx).mem b B →
      ∃ p, (smdl_structure_l I (R := R) nx).mem p B ∧ Pair_d (smdl_structure_l I (R := R) nx) p a b)
    (nb : Nonempty {x // (smdl_structure_l I (R := R) nx).mem x B})
    (ρ : Env (rt_model_l B nb) 22) (reply : Formula.satisfies ρ tg_reply0_m)
    (carrier : ∀ x, M.mem x Γ ↔ M.mem x N ∧ M.PairMember I x B.val R)
    (ft : M.IsSetInjectionFromTo I t Γ P)
    (image : ∀ E, M.PairMember I E H.val S ↔ ∃ x, M.mem x Γ ∧ M.PairMember I x E t)
    (pred : ∀ x E, M.PairMember I x E t → ∀ y,
      M.PairMember I y E S ↔ ∃ a, M.PairMember I a x R ∧ M.PairMember I a y t) :
    ∃ η : Env (smdl_structure_l I (R := S) ny) 22,
      (∀ i, M.PairMember I (ρ.bound i).val.val (η.bound i).val t) ∧ Formula.satisfies η tg_reply0_m := by
  let P₀ := smdl_structure_l I (R := S) ny
  obtain_dep ⟨ht,pairs⟩ := rr_native_pair_l I nx ny B H pair carrier ft image pred
  obtain_dep ⟨v, hv⟩ := Classical.axiomOfChoice (fun i : Fin 22 => ft.1.2.2 (ρ.bound i).val.val
    ((carrier _).mpr ⟨(ρ.bound i).val.property, (ρ.bound i).property⟩))
  have vh i : P₀.mem ⟨v i, (hv i).1⟩ H :=
    (image (v i)).mpr ⟨_, ft.1.input_mem_of_pairMember (hv i).2, (hv i).2⟩
  let nh : Nonempty {x : P₀.Domain // P₀.mem x H} := ⟨⟨⟨v 0, (hv 0).1⟩, vh 0⟩⟩
  let ε : Env (rt_model_l H nh) 22 :=
    ⟨fun i => ⟨⟨v i, (hv i).1⟩, vh i⟩, fun _ => ⟨⟨v 0, (hv 0).1⟩, vh 0⟩⟩
  have transferred := (rr_native_slice_l I nx ny B H nb nh carrier ft image pred
    tg_reply0_m tg_reply0_closed_l ρ ε (fun i => (hv i).2)).mp reply
  let slots : Fin 7 → Term 22 := Fin.cases (.bound 15) (Fin.cases (.bound 16) (Fin.cases (.bound 17)
    (Fin.cases (.bound 18) (Fin.cases (.bound 19) (Fin.cases (.bound 20) (fun _ => .bound 21))))))
  have actual := tg_reply_source_l hP ht nh pairs ε (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
    (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) slots transferred
  let η := image_env_l Subtype.val ε
  refine ⟨η, fun i => (hv i).2, ?_⟩
  apply (tg_reply_sat_l hP η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (.bound 12) (.bound 13) (.bound 14) slots).mpr
  simpa only [η, @eval_image_env_l (rt_model_l H nh) P₀ Subtype.val] using actual

end YesMetaZFC.SetTheory.LargeCardinal
