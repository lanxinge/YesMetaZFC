import YesMetaZFC.SetTheory.Descriptive.Game.Alternating
import YesMetaZFC.SetTheory.Descriptive.Game.ADPlus
open scoped YesMetaZFC.Tactic.Slim

/-! # Moschovakis 编码博弈

目标关系 R 在序数 γ 的每一行都非空，答案允许保留一行的多个值。
以“此前各行均已出现”为进度，不要求每个试探码的定义域本身是初段。
下述四种操作只涉及实数和序数上的表，不预设任何目标关系已经有代码。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Mc_hit_d / mc_hit_m (H c i y) in M :=
  ⟪∃ p, KPair_d(p,i,y) ∧ Rd_entry_d(c,p,H)⟫

set_predicate Mc_row_d / mc_row_m (B H c i) in M :=
  ⟪∃ y ∈ B, Mc_hit_d(H,c,i,y)⟫

set_predicate Mc_ok_d / mc_ok_m (B γ H R c) in M :=
  ⟪∀ i ∈ γ, ∀ y ∈ B, Mc_hit_d(H,c,i,y) → Rd_entry_d(i,y,R)⟫

/-- 第二方必须在第一方已覆盖的每个初段之后再覆盖一行。 -/
set_predicate Mc_beat_d / mc_beat_m (B γ H R c d) in M :=
  ⟪Mc_ok_d(B,γ,H,R,c) → Mc_ok_d(B,γ,H,R,d) ∧
    ∀ i ∈ γ, (∀ j ∈ i, Mc_row_d(B,H,c,j)) → Mc_row_d(B,H,d,i)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 取 Q 的前 α 行的全部输入，收集其第二方应答的值。 -/
set_predicate Mc_flow_d / mc_flow_m (ω B F E V L R H r Q α i y) in M using I :=
  ⟪∃ β ∈ α, ∃ u ∈ B, Rd_entry_d(β,u,Q) ∧ ∃ v ∈ B,
    alt_reply_sat_l[false] (ω,B,F,E,V,L,R,r,u,v) ∧ Mc_hit_d(H,v,i,y)⟫

structure Mc_rules_d (I : kpair_convention_l.Interpretation M) (ω B F E V L R γ H : M.Domain) : Prop where
  insert : ∀ c a z, M.mem c B → M.mem a γ → M.mem z B → ∃ d, M.mem d B ∧
    ∀ i y, M.mem i γ → M.mem y B → (Mc_hit_d H d i y ↔ Mc_hit_d H c i y ∨ i = a ∧ y = z)
  first : ∀ r, M.mem r B → ∃ c, M.mem c B ∧ ∀ i y, M.mem i γ → M.mem y B →
    (Mc_hit_d H c i y ↔ ∃ u v, M.mem u B ∧ M.mem v B ∧
      Alt_reply_d I true ω B F E V L R r u v ∧ Mc_hit_d H u i y)
  second : ∀ r, M.mem r B → ∃ Q, (∀ a, M.mem a γ → ∃ u, M.mem u B ∧ Rd_entry_d a u Q) ∧
    (∀ a u, M.mem a γ → M.mem u B → Rd_entry_d a u Q → ∀ i y, M.mem i γ → M.mem y B →
      (Mc_hit_d H u i y ↔ Mc_flow_d I ω B F E V L R H r Q a i y)) ∧
    ∃ c, M.mem c B ∧ ∀ i y, M.mem i γ → M.mem y B →
      (Mc_hit_d H c i y ↔ Mc_flow_d I ω B F E V L R H r Q γ i y)

set_predicate Mc_code_d / mc_code_m (B γ H D c) in M :=
  ⟪c ∈ B ∧ Mc_ok_d(B,γ,H,D,c) ∧ ∀ i ∈ γ, Mc_row_d(B,H,c,i)⟫

set_predicate Mc_state_d / mc_state_m (B γ H D Q a) in M :=
  ⟪∀ c ∈ B, Rd_entry_d(a,c,Q) → Mc_ok_d(B,γ,H,D,c) ∧ (∀ i ∈ a, Mc_row_d(B,H,c,i))⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω B F E V L R γ H D : M.Domain}
    (base : Alt_base_d I ω B F E V L R)
    (ord : M.IsOrdinal γ) (rules : Mc_rules_d I ω B F E V L R γ H)
include rules

/-- 第一方的全部回答合在一起。若有第一处空行，向这个并添一对即胜过其回答。 -/
theoremₛ Mc_rules_d.first_code_l (total : ∀ i, M.mem i γ → ∃ y, M.mem y B ∧ Rd_entry_d i y D)
    {r} (hr : M.mem r B) (win : ∀ u v, M.mem u B → M.mem v B →
      Alt_reply_d I true ω B F E V L R r u v → ¬ Mc_beat_d B γ H D u v)
    (frame : Alt_base_d I ω B F E V L R) (order : M.IsOrdinal γ) :
    ∃ c, Mc_code_d B γ H D c := by
  obtain ⟨c,hc,read⟩ := rules.first r hr
  have clean u v (hu : M.mem u B) (hv : M.mem v B) (reply : Alt_reply_d I true ω B F E V L R r u v) :
      Mc_ok_d B γ H D u := Classical.byContradiction fun bad =>
    win u v hu hv reply (fun h => (bad h).elim)
  have ok : Mc_ok_d B γ H D c := by
    intro i hi y hy hit
    obtain ⟨u,v,hu,hv,reply,h⟩ := (read i y hi hy).mp hit
    exact clean u v hu hv reply i hi y hy h
  refine ⟨c,hc,ok,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro gap
  letₛ X := ⟪j ∈ γ | ¬ Mc_row_d(B,H,c,j)⟫
  obtain ⟨a,ha,first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) ⟨i,(hX i).mpr ⟨hi,gap⟩⟩
  obtain ⟨ag,none⟩ := (hX a).mp ha
  obtain ⟨z,hz,az⟩ := total a ag
  obtain ⟨d,hd,write⟩ := rules.insert c a z hc ag hz
  obtain ⟨u,hu,reply⟩ := frame.first_l hZF hr hd
  refine win u d hu hd reply (fun _ => ⟨?_,?_⟩)
  · intro j hj y hy hit
    rcases (write j y hj hy).mp hit with h | ⟨rfl,rfl⟩
    · exact ok j hj y hy h
    · exact az
  · intro j hj before
    rcases order.compare_eq_l hZF.1 hj ag with eq | ja | aj
    · subst j
      exact ⟨z,hz,(write a z ag hz).mpr (Or.inr ⟨rfl,rfl⟩)⟩
    · have hit : Mc_row_d B H c j := Classical.byContradiction fun miss => first j ((hX j).mpr ⟨hj,miss⟩) ja
      obtain ⟨y,hy,h⟩ := hit
      exact ⟨y,hy,(write j y hj hy).mpr (Or.inl h)⟩
    · obtain ⟨y,hy,h⟩ := before a aj
      exact (none ⟨y,hy,(read a y ag hy).mpr ⟨u,d,hu,hd,reply,h⟩⟩).elim

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω B F E V L R γ H D : M.Domain}
  (base : Alt_base_d I ω B F E V L R)
  (ord : M.IsOrdinal γ) (rules : Mc_rules_d I ω B F E V L R γ H)
include base ord rules

/-- 第二方的应答可按行递增地应用。对同一行的每个代表同时作归纳，
从未选择一张序数到实数的截面。 -/
theoremₛ Mc_rules_d.second_code_l {r} (hr : M.mem r B) (win : ∀ u v, M.mem u B → M.mem v B →
      Alt_reply_d I false ω B F E V L R r u v → Mc_beat_d B γ H D u v) :
    ∃ c, Mc_code_d B γ H D c := by
  obtain ⟨Q,onto,read,c,hc,last⟩ := rules.second r hr
  have step a d (ag : M.MemberSubset a γ)
      (eq : ∀ i y, M.mem i γ → M.mem y B → (Mc_hit_d H d i y ↔ Mc_flow_d I ω B F E V L R H r Q a i y))
      (ih : ∀ i, M.mem i a → Mc_state_d B γ H D Q i) :
      Mc_ok_d B γ H D d ∧ ∀ i, M.mem i a → Mc_row_d B H d i := by
    constructor
    · intro i hi y hy hit
      obtain ⟨j,hj,u,hu,ju,v,hv,reply,h⟩ := (eq i y hi hy).mp hit
      exact (win u v hu hv reply (ih j hj u hu ju).1).1 i hi y hy h
    · intro i hi
      obtain ⟨u,hu,iu⟩ := onto i (ag i hi)
      obtain ⟨v,hv,reply⟩ := base.second_l hZF hr hu
      obtain ⟨clean,rows⟩ := ih i hi u hu iu
      obtain ⟨y,hy,hit⟩ := (win u v hu hv reply clean).2 i (ag i hi) rows
      exact ⟨y,hy,(eq i y (ag i hi) hy).mpr ⟨i,hi,u,hu,iu,v,hv,reply,hit⟩⟩
  have all a (ha : M.mem a γ) : Mc_state_d B γ H D Q a := by
    apply Classical.byContradiction
    intro bad
    letₛ X := ⟪i ∈ γ | ¬ Mc_state_d(B,γ,H,D,Q,i)⟫
    obtain ⟨b,hb,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) ⟨a,(hX a).mpr ⟨ha,bad⟩⟩
    obtain ⟨bg,fail⟩ := (hX b).mp hb
    refine fail (fun u hu bu => step b u (ord.transitive b bg) (read b u bg hu bu) ?_)
    intro i hi
    exact Classical.byContradiction fun h => min i ((hX i).mpr ⟨ord.transitive b bg i hi,h⟩) hi
  exact ⟨c,hc,step γ c (fun _ h => h) last all⟩

/-- 只对“按行超越”的一场博弈使用 AD。 -/
theoremₛ Mc_rules_d.code_l (ad : AD_d I)
    (total : ∀ i, M.mem i γ → ∃ y, M.mem y B ∧ Rd_entry_d i y D) :
    ∃ c, Mc_code_d B γ H D c := by
  obtainₛ P, rel, edges := ⟪u, v ∈ B | Mc_beat_d(B,γ,H,D,u,v)⟫ using I
  rcases base.compare_l hZF ad P with ⟨r,hr,win⟩ | ⟨r,hr,win⟩
  · exact rules.first_code_l hZF total hr (fun u v hu hv reply beat => win u v hu hv reply
      ((edges u v).mpr ⟨hu,hv,beat⟩)) base ord
  · exact rules.second_code_l hZF base ord hr fun u v hu hv reply =>
      ((edges u v).mp (win u v hu hv reply)).2.2

end YesMetaZFC.SetTheory.Descriptive
