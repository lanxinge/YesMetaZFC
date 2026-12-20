import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestPullback

/-! # 首个遗漏层在最小测试等级上的生成性

先取含有低序数、关系及一个项码的最小闭壳。逆坍塌保持测试，故在坍塌层
仍能截出同一个新集合。若层号严格下降，原层已经含有这个集合，矛盾。
这里认出的全层是壳的传递坍塌。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A η L α X Y γ O c R n G H i : M.Domain}

theoremₛ Ra_order_value_d.same_l (K : M.Models KPi) {δ P} (og : M.IsOrdinal γ)
    (o : Ra_order_value_d A γ X O) (od : M.IsOrdinal δ) (p : Ra_order_value_d A δ X P) :
    γ = δ ∧ O = P := by
  let k := (KPi.models_iff_l.mp K).1
  rcases KP.ordinal_trichotomy_l k og od with rfl | lt | gt
  · exact ⟨rfl,(ra_order_value_unique_l K o p).2⟩
  · exact (KP.mem_irrefl_d k X (ra_order_mem_l K od lt o p)).elim
  · exact (KP.mem_irrefl_d k X (ra_order_mem_l K og gt p o)).elim

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 式 (2.3)。s 恰为 u+1，参数 q 为原测试项码的坍塌像。 -/
theoremₛ Ra_degree_d.generated_l (hw : M.IsOmega ω)
    (lev : Ja_value_d A η L) (ht : Ra_height_d η L) (ie : M.mem i η) (rel : M.IsSetRelationOn I A i)
    (gap : Ra_first_gap_d A η L α X Y) (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X O)
    (hs : Spred_d I c X A R) (d : Ra_degree_d k ω A X O η L n G H) :
    ∃ u s q, M.mem i u ∧ M.mem ω u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧
      M.SuccessorOf s u ∧ Ra_thull_d X G s A q X := by
  obtain_dep ⟨v,W,ve,_,wx,_,p,px,read⟩ := d.witness_l Z hw gap og ord hs
  have lim := ht.limit_l K lev ⟨i,ie⟩
  obtain_dep ⟨w,we,lw,iw,vw⟩ := ja_inner_limit_pair_l Z lim lev ht ie ve
  obtain_dep ⟨u,ue,lu,wu⟩ := ja_inner_limit_l Z lim lev ht we
  have ωu := ordinal_down_l k (hw.isOrdinal k) lu.1 (ra_limit_omega_l Z hw lw) wu
  have iu := lu.1.transitive _ wu _ iw
  have vu := lu.1.transitive _ wu _ vw
  obtain_dep ⟨s,os,us⟩ := KP.ordinal_successor_l k lu.1
  have tx := ja_value_trans_l K gap.level
  have cl := ja_value_closed_l K gap.ordinal gap.level
  have ix := ja_value_ordinals_l K gap.ordinal gap.level i (gap.above i ie)
  have ax := cl.relation_l k ix rel
  have ux := ja_value_ordinals_l K gap.ordinal gap.level u (gap.above u ue)
  have sx : M.MemberSubset s X := fun x h => ((us x).mp h).elim (tx u ux x)
    (fun e => (Z.1.eq_of_same_members _ _ e).symm ▸ ux)
  obtain_dep ⟨U,hull⟩ := ra_thull_exists_l Z cl.1 d.1.functions_l.1 sx ax px
  have su := hull.1
  have is' := os.transitive i ((us i).mpr (.inl iu))
  have low : M.MemberSubset ω U := fun x xw => su x (os.transitive ω ((us ω).mpr (.inl ωu)) x xw)
  have closed := hull.2.2.2.1
  obtain_dep ⟨b,B,j,ob,lb,ba,emb,bij,fix,aa⟩ :=
    closed.collapse_l Z hw gap.ordinal gap.level og ord hs d.1 low os.transitive su is' rel hull.2.1
  obtain_dep ⟨e,Q,c',R',sb,src,f⟩ := emb
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 hs src
  obtain_dep ⟨q,bb,qp⟩ := bij.2 p hull.2.2.1
  obtain_dep ⟨δ,P,od,order⟩ := ja_order_rep_l Z ob lb
  obtainₛ E,space := ⟪ω ⟶ B⟫ using I
  obtain_dep ⟨S,T,grade,_⟩ := ra_grade_exists_l Z hw ob lb od order sb space n d.1.unfold_l.1
  have ⟨op,ev⟩ := f.grade_l Z hw ob lb gap.ordinal gap.level od order og ord sb hs bij grade d.1 closed
  have m := f.s0_l I
  have tb := ja_value_trans_l K lb
  have cb := (ja_value_closed_l K ob lb).1
  -- 保持的是低序数上的逐点测试，不把 W 自身作为参数。
  have vs := (us v).mpr (.inl vu)
  have vb := m.inject.1.input_mem_of_pairMember (fix v vs)
  have test : Ra_test_d B T v W :=
    ⟨q,bb,fun x => (read x).trans (and_congr_right fun xv =>
      (m.pos_l k sb hs tb tx cb grade.functions_l.2 d.1.functions_l.2 ev qp
        (fix x (os.transitive v vs x xv))).symm)⟩
  have eq : b = α := by
    rcases KP.ordinal_trichotomy_l k ob gap.ordinal with eq | lt | gt
    · exact eq
    · obtain_dep ⟨C,step⟩ := ja_step_exists_l K A B
      have wc := test.step_l Z hw ob lb step od order sb grade ((ja_step_spec_l K step).2.1 v vb) (tb v vb)
      exact (wx ((ja_value_equation_l K gap.level W).mpr ⟨b,lt,B,lb,C,step,wc⟩)).elim
    · exact (KP.mem_irrefl_d k α (ba α gt)).elim
  subst b
  have eqB := ja_value_unique_l K lb gap.level
  subst B
  obtain ⟨rfl,rfl⟩ := order.same_l K od og ord
  obtain ⟨rfl,rfl⟩ := grade.unique_l Z hw tx cb d.1
  exact ⟨u,s,q,iu,ωu,ue,lu,us,hull.pull_l Z sb hs m tb tx grade.functions_l.1 op cb bij fix aa qp⟩

end YesMetaZFC.SetTheory.InnerModel
