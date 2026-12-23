import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.HigherTable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ProjectionJump

/-! # 模型内部有限次的投射与整表归纳
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f P i r A n h H D F β m E B W : M.Domain}
variable {G ρ τ ν θ K l : M.Domain}

/-- 到第 m 行为止仅在各站检查真表的正向传递、投射截面和越界障碍。
最后一行不再要求下一行的条目传递。 -/
def Ild_chain_d (l : M.Models KP) (ω G H P m : M.Domain) : Prop :=
  ∀ n, M.mem n m ∨ n = m → Ild_stable_d l ω G H P n ∧
    ¬ Ild_jump_d l ω G H P n ∧ (M.mem n m → Ild_queries_d l ω G H P n)

/-- 极限对整张理论同时保持和反射，包括高于投射处偶然存在的表。 -/
def Ild_tower_d (l : M.Models KP) (ω H P m e Y β : M.Domain) : Prop :=
  ∀ n, M.mem n m ∨ n = m → ∀ E τ, Rth_level_d l ω e Y β n E τ →
    Ild_tables_d l ω H P n E ∧ Ild_exact_d l ω H P n E τ ∧
    (M.mem n m → ∀ i X A f c R θ D ρ, Ild_row_d l ω H P n i X A f c R θ D ρ →
      Ild_query_d l ω c X D ρ e Y E τ f)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys
variable (hw : M.IsOmega ω) (mw : M.mem m ω) (sy : Spred_d I e Y B S)
    (ht : Ra_height_d β Y) (wy : M.mem ω Y)
include hw mw sy ht wy

/-- 行号在模型的 ω 中取值。若结论失败，在模型内部取第一张错误行，
其前一行已准确，故可对本行的每个条目使用一次存在块反射。 -/
theoremₛ Ild_limit_d.hierarchy_l (chain : Ild_chain_d k ω G H P m) :
    Ild_tower_d k ω H P m e Y β := by
  haveₛ⟨_,oy,ly⟩ := sys.level
  have ob := (ht.nonempty_limit_l Z oy ly wy).1
  have om := hw.members_areOrdinals k _ mw
  letₛ r := ⟪succₛ(m)⟫
  obtainₛ W,read := ⟪n ∈ r | ∃ E τ, Rth_level_d(ω,e,Y,β,n,E,τ) ∧
    ¬ (Ild_tables_d(ω,H,P,n,E) ∧ Ild_exact_d(ω,H,P,n,E,τ))⟫
  have ok : ∀ i, ¬ M.mem i W := by
    intro i iw
    haveₛ⟨n,nw,least⟩ := KP.mem_minimal_exists_d k ⟨i,iw⟩
    haveₛ⟨nr,E,τ,dst,bad⟩ := (read n).mp nw
    have nm := (hr _).mp nr
    haveₛ⟨stable,no,_⟩ := chain n (nm.imp_right (fun h => Z.1.eq_of_same_members n m h))
    apply bad
    suffices tabs : Ild_tables_d k ω H P n E from
      ⟨tabs,(sys.projection_l Z hw sy ht wy dst stable tabs).mpr no⟩
    rcases dst.unfold_l.2.2 with ⟨zero,base⟩ | ⟨d,dn,F,ν,su,prev,up⟩
    · exact sys.first_tables_l Z hw zero sy ht base stable
    have dm : M.mem d m := nm.elim (fun h => om.transitive _ h _ dn) (fun h => (h d).mp dn)
    have before : Ild_tables_d k ω H P d F ∧ Ild_exact_d k ω H P d F ν :=
      Classical.byContradiction fun fail => least _ ((read d).mpr
        ⟨(hr _).mpr (.inl dm),F,ν,prev,fail⟩) dn
    exact sys.next_tables_l Z hw su sy ht prev up before.2 ((chain _ (.inl dm)).2.2 dm) stable
  intro n nm E τ dst
  have nr := (hr n).mpr (nm.imp_right fun h i => by rw [h])
  have good : Ild_tables_d k ω H P n E ∧ Ild_exact_d k ω H P n E τ :=
    Classical.byContradiction fun fail => ok _ ((read _).mpr ⟨nr,E,τ,dst,fail⟩)
  exact ⟨good.1,good.2,fun lt _ _ _ _ _ _ _ _ _ row =>
    sys.query_l Z hw ob sy ht dst good.2 ((chain _ nm).2.2 lt) row⟩

end YesMetaZFC.SetTheory.LargeCardinal
