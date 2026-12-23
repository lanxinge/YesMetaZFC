import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CutDegree
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CutUltrapower
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.SliceComparison
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ProjectumAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerDegrees
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DegreeProjection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.WeakSubsets

/-! # 从首个缺失理论构造实际次数的作用
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d γ f P i x a b δ A V n z t h H : M.Domain}
variable {D F p v β m E B J L Q T U W G N a' x' ρ σ τ Y₀ j₀ : M.Domain}
variable {P₁ π ν θ p' G₀ G₁ J₀ K C R₀ z' t' : M.Domain}

/-- 一级作用保留因子与截点的比较。高次作用计算全部较低投射，
在末行给出零次因子的固定范围与投射等式失效时的生成障碍。 -/
abbrev Eu_theory_d (l : M.Models KP) (ω c X b Y U j d P L F J Y₀ j₀ f : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) (sy : Spred_d (kp_pair_l l) b Y U S) (kind : Ru_kind M) : Prop :=
  match kind with
  | .one => ∃ σ ν τ, E1_projection_d l ω c X b Y U d P L J j Y₀ j₀ f σ ν τ hs sy
  | .step θ m D σ =>
    (∃ V, M.MemberSubset V Y ∧ Ra_level_d V Y) ∧ Ra_closed_d U Y ∧
      Eu_lower_d l ω c X b Y θ m d L F J j hs sy ∧
      (∃ n A ρ β E τ ν, Eu_projection_d l ω c X b Y θ m D σ d P L F J j Y₀ j₀ f hs sy n A ρ β E τ ν) ∧
      (∀ a a' x x' t t', Rd_entry_d a a' j → Rd_entry_d x x' j → Rd_entry_d t t' j →
        (Ra_mc_d l ω c X a x t ↔ Ra_mc_d l ω b Y a' x' t')) ∧
      ∃ ρ τ, Ra_pr1_d l ω c X ρ ∧ Ra_pr1_d l ω b Y τ ∧ Eu_image_d ω X Y d L F J j ρ τ ∧
        ∀ a a' p p' z z', Rd_entry_d a a' j → Rd_entry_d p p' j → Rd_entry_d z z' j →
          (Rth_cut_row_d l ω c X ρ a p z ↔ Rth_cut_row_d l ω b Y τ a' p' z')

/-- 在同一低层边上比较零次和指定的正次数。非良基时保留实际关系与下降列，
良基时得到共同的低层目标和由同名因子交换的对角图。 -/
def Eu_result_d (l : M.Models KP) (ω D N U B c R d H L F G₀ R₀ : M.Domain)
    (kind : Ru_kind M) : Prop :=
  ∃ P G Q V π, ∃ src : Eu_base_d l ω c U B R d H P kind, Eg_edge_d l ω H V π d L F ∧
    Ew_raw_d ω d L P U F G Q ∧
    (Ew_obstruction_d l ω d L F H N U G Q ∨
      ∃ Y J b A S j Y₀ J₀ j₀ f, ∃ act : Eu_action_d l ω c U B R d H P L F G Q Y J b A S j kind,
        Ew_action_d l ω D U d L F G₀ R₀ Y₀ J₀ j₀ ∧
        M.IsRestrictionOf (kp_pair_l l) π j H ∧ M.IsRestrictionOf (kp_pair_l l) π j₀ H ∧
        Eu_factor_d l U V Y₀ J₀ j₀ Y J j f ∧ Ew_weak_d d U Y ∧
        Eu_theory_d l ω c U b Y A j d P L F J Y₀ j₀ f src.model act.quot.target kind)

/-- n 是从零计数的首个缺表级。正次数下保留一级比较；
若 n = m + 2，实际代表由第 m 行的单表查询定义。 -/
def Eg_evaluated_d (l : M.Models KP) (ω D N a U W d θ H L F G₀ R₀ : M.Domain) : Prop :=
  ∃ δ P T B c R n G ρ, Eg_degree_d l ω D a U W d θ H δ P T B c R n G ρ ∧
    (Num_d 0 n ∨ (¬ Num_d 0 n ∧ Eu_result_d l ω D N U B c R d H L F G₀ R₀ .one ∧
      (Num_d 1 n ∨ ∃ i m E τ, M.SuccessorOf n i ∧ M.SuccessorOf i m ∧
        Eu_result_d l ω D N U B c R d H L F G₀ R₀ (.step δ m E τ))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Eg_floor_d.positive_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (floor : Eg_floor_d D B N d a U θ H)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N) (acc : Ra_acceptable_d k B γ)
    (inside : M.mem L N) (row : Eg_record_d k ω B L d F X) (large : ¬ Ra_number_d d N L)
    (zero : Ew_raw_d ω d L U U F G₀ R₀)
    (model : Spred_d I c U A R) (ca : Ra_closed_d A U)
    (old : Rs_def_d model (n := 2) (fun v => Ra_cut_d D (v 0) (v 1)))
    (kind : Ru_kind M) (ready : Ru_ready_d k ω c U d kind) :
    Eu_result_d k ω D N U A c R d H L F G₀ R₀ kind := by
  haveₛ⟨P₁,pool⟩ := eu_pool_l Z ω c U kind
  have src : Eu_base_d k ω c U A R d H P₁ kind := ⟨hw,model,ca,pool,ready,
    D,θ,a,floor.limit,floor.source,floor.height,floor.above,floor.size,floor.cut⟩
  haveₛ⟨lg,wd,hx,V,π,edge,base⟩ := floor.edge_l Z hw og ln acc inside row large
  haveₛ⟨G₁,Q,raw⟩ := ew_raw_l Z hw d L P₁ U F
  refine ⟨P₁,G₁,Q,V,π,src,edge,raw,?_⟩
  by_cases good : Wf_rel_d G₁ Q
  case neg =>
    exact .inl (floor.failure_l Z hw dc og ln (fun i h => acc i (og.transitive _ lg _ h))
      row wd hx edge base (src.sections_l Z) raw good)
  haveₛ⟨Y,J,col⟩ := wc_map_exists_l Z good
  haveₛ⟨b,C,S,uq⟩ := src.quotient_l Z floor.cut.ordinal floor.cut.level old base raw col
  haveₛ⟨j,Y₀,J₀,j₀,f,act,col₀,diag,co,edge₀,res,res₀,fac⟩ :=
    uq.compare_l Z zero floor.limit.1 floor.source floor.agree edge
  have du := floor.agree.sub _ floor.agree.index
  have passive := edge₀.map.passive_l Z hw floor.cut.ordinal floor.cut.level col₀.transitive co ⟨d,du⟩
  have fn := row.internal_l Z hw (fun i h => acc i (og.transitive _ lg _ h)) og ln inside
  have weak := edge₀.weak_l Z hw floor.cut.ordinal floor.cut.level floor.limit.1 floor.source
    og ln floor.agree floor.low fn
  refine .inr ⟨Y,J,b,C,S,j,Y₀,J₀,j₀,f,act,⟨⟨col₀,diag⟩,edge₀,co,weak,passive⟩,res,res₀,fac,
    fac.weak_l Z act zero col₀ weak,?_⟩
  cases kind with
  | one => exact fac.projection_l Z act zero col₀ edge₀.map.inject.1
  | step _ _ _ _ =>
    haveₛ⟨⟨_,V,_,_,vy,lev⟩,cl⟩ := uq.level_l Z
    haveₛ⟨_,_,ρ,_,_,pr,_,_⟩ := uq.base_l Z
    haveₛ⟨τ,dst,_⟩ := ra_pr1_exists_l Z hw uq.target col.transitive
    have img := act.first_image_l Z pr dst
    exact ⟨⟨V,vy,lev⟩,cl,act.lower_degrees_l Z,
      fac.high_projection_l Z act zero col₀ edge₀.map.inject.1,(fun _ _ _ _ _ _ => act.table_iff_l Z),ρ,τ,pr,dst,img,
      fun _ _ _ _ _ _ => act.second_l Z pr (ν := τ) img⟩

/-- 作用段的第一投射由分出的混合谓词计算。正次数排除投射不超过 d 的一支，
故 d 在第一投射之下。这里使用的所有代表图均由该结构实际生成。 -/
theoremₛ Eg_degree_d.evaluate_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (floor : Eg_floor_d D B N d a U θ H)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N) (acc : Ra_acceptable_d k B γ)
    (inside : M.mem L N) (row : Eg_record_d k ω B L d F X) (large : ¬ Ra_number_d d N L)
    (zero : Ew_raw_d ω d L U U F G₀ R₀)
    (grade : Eg_degree_d k ω D a U W d θ H δ P T A c R n G ρ) :
    Eg_evaluated_d k ω D N a U W d θ H L F G₀ R₀ := by
  refine ⟨δ,P,T,A,c,R,n,G,ρ,grade,?_⟩
  by_cases z : Num_d 0 n
  · exact .inl z
  have ca := grade.degree.amenable
  haveₛ⟨σ,pr,_,first,gap,_⟩ := grade.degree.test
  have ds := (gap.resolve_left (fun le => z (first.mpr le))) d floor.above
  have model := grade.degree.model
  have tr := ja_value_trans_l K floor.cut.level
  have old := grade.split.pair.cut_formula_l Z model tr ca
  have apply' := floor.positive_l Z hw dc og ln acc inside row large zero model ca old
  refine .inr ⟨z,apply' .one ⟨σ,pr,ds⟩,?_⟩
  have wd := (floor.edge_l Z hw og ln acc inside row large).2.1
  rcases grade.degree.first.drop.stage_l Z hw wd floor.cut.ordinal floor.cut.level grade.height model ca old
    with bad | one | ⟨i,m,E,τ,ni,im,stage⟩
  · exact (z bad).elim
  · exact .inl one
  · exact .inr ⟨i,m,E,τ,ni,im,apply' (.step δ m E τ) ⟨grade.height,stage⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
