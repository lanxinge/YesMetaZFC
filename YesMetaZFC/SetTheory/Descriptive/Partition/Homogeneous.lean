import YesMetaZFC.SetTheory.Descriptive.Partition.Score
open scoped YesMetaZFC.Tactic.Slim

/-! # 固定指数的二色分割

以任意一份递增枚举为输入，不要求定义域的序型等于齐次集的序型。
输出是无界的齐次集，且所有由同一行集编号的序列都有界。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Kv_legal_d / kv_legal_m (γ H U c u) in M :=
  ⟪∀ i ∈ γ, Kt_head_d(H,U,c,i) → Kt_row_d(H,U,u,i)⟫

variable (J : kpair_convention_l.Interpretation M) in
/-- 第二方不先出错，且在双方都合法时产出给定颜色。 -/
set_predicate Kv_win_d / kv_win_m (ω τ δ γ H G U P c u) in M using J :=
  ⟪Kv_legal_d(γ,H,U,c,u) ∧ (Kv_legal_d(γ,H,U,u,c) →
    ∃ f ∈ P, Kv_score_d(ω,τ,δ,H,G,c,u,f))⟫

theoremₛ Kv_legal_d.other_l {γ H U c u : M.Domain} (ord : M.IsOrdinal γ)
    (hE : Extensional M) (bad : ¬ Kv_legal_d γ H U c u) : Kv_legal_d γ H U u c := by
  intro i hi head
  apply Classical.byContradiction
  intro no
  apply bad
  intro j hj h
  rcases ord.compare_eq_l hE hi hj with rfl | ij | ji
  · exact head.1
  · exact (no (h.2 i ij)).elim
  · exact head.2 j ji

noncomputable defₛ Kp_hom_d (τ δ : M.Domain) : Prop :=
  ∀ P : M.Domain, ∃ A, M.MemberSubset A δ ∧ (∀ i, M.mem i δ → ∃ a, M.mem a A ∧ M.mem i a) ∧
    ((∀ f, Kp_inc_d τ A f → M.mem f P) ∨ (∀ f, Kp_inc_d τ A f → ¬ M.mem f P))

variable {ω B F E V L R γ H K z o δ G U D τ : M.Domain}
    (run : Kt_run_d I ω B F E V L R γ H K z o δ G U D)
    (frame : Alt_base_d I ω B F E V L R) (ord : M.IsOrdinal γ)
    (rules : Mc_rules_d I ω B F E V L R γ H) (ad : AD_d I)
    (ot : M.IsOrdinal τ) (mult : M.IsOrdinalMultiplication I γ ω τ)
    (small : M.CardinalLessOrEqual I ω γ)
include run frame ord rules ad ot mult small

theoremₛ Kt_run_d.color_l (b : Bool) {r P} (hr : M.mem r B)
    (win : ∀ c u, M.mem c B → M.mem u B → Alt_map_d I b ω B F E V L R r c u →
      if b then ¬ Kv_win_d I ω τ δ γ H G U P u c else Kv_win_d I ω τ δ γ H G U P c u) :
    ∃ A, M.MemberSubset A δ ∧ (∀ i, M.mem i δ → ∃ a, M.mem a A ∧ M.mem i a) ∧
      ∀ f, Kp_inc_d τ A f → (if b then ¬ M.mem f P else M.mem f P) := by
  have legal : Kt_check_d I b ω B F E V L R γ H r U U := by
    intro c hc u hu ans
    have h := win c u hc hu ans
    cases b
    · exact h.1
    · apply Classical.byContradiction
      intro no
      exact h ⟨Kv_legal_d.other_l ord Z.1 no,fun ok => (no ok).elim⟩
  obtain ⟨m,jump,rate⟩ := run.jump_l Z b hr legal
  obtain ⟨A,family⟩ := kl_family_l Z frame.baire.1 jump
    ((run.regular_l Z frame ord rules ad).restrict_l Z small)
  refine ⟨A,family.sub,family.unbounded,fun f inc => ?_⟩
  obtain ⟨p,fn,flat⟩ := kv_flatten_l Z frame.baire.1 ot mult jump family inc
  obtain ⟨c,hc,rows,read⟩ := run.code_l Z frame ord rules ad fn
  have code : Kv_code_d H U G γ c p := ⟨rows,read⟩
  obtain ⟨f',ans,graph,_⟩ := frame.response_l Z b hr
  obtain ⟨u,hu,cu⟩ := ans.2.2 c hc
  have reply := ((graph c u).mp cu).2.2
  have score := code.score_l Z run ot mult jump family inc fn flat rate hc hu reply
  have result := win c u hc hu reply
  have other : Kv_legal_d γ H U u c := fun i hi _ => rows i hi
  cases b
  · obtain ⟨g,hg,check⟩ := result.2 other
    exact check.unique_l Z jump.ord run.chain.total score ▸ hg
  · exact fun hf => result ⟨other,fun _ => ⟨f,hf,score.swap_l Z⟩⟩

theoremₛ Kt_run_d.homogeneous_l : Kp_hom_d τ δ := by
  intro P
  obtainₛ Q,rel,read := ⟪c, u ∈ B | Kv_win_d(ω,τ,δ,γ,H,G,U,P,c,u)⟫ using I
  rcases frame.compare_l Z ad Q with ⟨r,hr,win⟩ | ⟨r,hr,win⟩
  · obtain ⟨A,sub,un,hit⟩ := run.color_l Z frame ord rules ad ot mult small true (P := P) hr
      (fun c u hc hu ans h => win u c hu hc ans ((read u c).mpr ⟨hu,hc,h⟩))
    exact ⟨A,sub,un,Or.inr hit⟩
  · obtain ⟨A,sub,un,hit⟩ := run.color_l Z frame ord rules ad ot mult small false (P := P) hr
      (fun c u hc hu ans => ((read c u).mp (win c u hc hu ans)).2.2)
    exact ⟨A,sub,un,Or.inl hit⟩

end YesMetaZFC.SetTheory.Descriptive
