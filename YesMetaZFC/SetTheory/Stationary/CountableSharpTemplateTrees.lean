import YesMetaZFC.SetTheory.Descriptive.Coding.RootedMap
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackMeasures
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import YesMetaZFC.SetTheory.Stationary.CountableSharpPullback
import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSet
import YesMetaZFC.SetTheory.InnerModel.Relative.AnalyticDiagonal
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests

section _merged_0_CountableTemplateFamily
/-! # 同一真值树的全部有限秩任务组成实际可数族 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Cr_prefix_d / cr_prefix_m (ω L h) in M :=
  ⟪Fn0_d(L,L,h) ∧ (∀ s t n, rd_entry0_sat_l(s,t,h) → n ∈ ω → Fn0_d(n,ω,s) → Fn0_d(n,ω,t)) ∧
    ∀ s t u v, rd_entry0_sat_l(s,t,h) → rd_entry0_sat_l(u,v,h) → s ⊆ u → t ⊆ v⟫

private set_predicate Cr_eval_d / cr_eval_m (h x y) in M :=
  ⟪∀ s t, rd_entry0_sat_l(s,t,h) → s ⊆ x → t ⊆ y⟫

variable (Z : M.Models ZF) in
private set_predicate Cr_task_pair_d / cr_task_pair_m (ω B L F H Q T S o d n E D c p) in M using Z, Z.1 :=
  ⟪∃ V W e f h, kpair0_sat_l(p,V,W) ∧ Formula.satisfies_isSingleton_iff(e,c) ∧ Fn0_d(B,B,f) ∧
    (∀ x y, rd_entry0_sat_l(x,y,f) ↔ x ∈ B ∧ rc_map_code_sat_l(ω,n,o,c,d,e,E,D,x,y)) ∧
    Cr_prefix_d(ω,L,h) ∧ (∀ x y, rd_entry0_sat_l(x,y,f) → Cr_eval_d(h,x,y)) ∧
    Tree_d(F,V) ∧ Tree_d(F,W) ∧ Tp_prefix_pull_d(ω,H,Q,F,h,T,V) ∧ Tp_prefix_pull_d(ω,H,Q,F,h,S,W)⟫

/-- 以同一个实际有限秩层为索引，一次选择所有拉回树。两侧共享各自标签的同一个前缀图。
    实际像合并为可直接交给扩壳的可数树族。 -/
theorem cr_task_family_l (CM : M.Models ZFC)
    {ω B L F H Q T S o d n E D X : M.Domain}
    (ba : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω B)
    (r : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X) (ow : M.mem o ω) (zero : Num_d 0 o)
    (sd : M.IsSingletonOf d o) (idx : Rc_index_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X n E D)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω L)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω Q F)
    (pos : Tree_d F T) (neg : Tree_d F S) :
    let Z := ZFC.models_zf_l CM
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ W, M.CardinalLessOrEqual I W ω ∧
      (∀ u, M.mem u W → ∃ h, Pf_map_d I ω L h ∧ Tree_d F u ∧
        (Tp_prefix_pull_d ω H Q F h T u ∨ Tp_prefix_pull_d ω H Q F h S u)) ∧
      ∀ c, M.mem c X → ∃ V U e f h, M.mem V W ∧ M.mem U W ∧ M.IsSingletonOf e c ∧ M.IsSetFunctionFromTo I f B B ∧
        (∀ x y, Rd_entry_d x y f ↔ M.mem x B ∧ ∃ j, Rc_task_code_d I ω o c d e E D x y j) ∧
        Pf_map_d I ω L h ∧ (∀ x y, Rd_entry_d x y f → Pf_eval_d h x y) ∧
        Tree_d F V ∧ Tree_d F U ∧ Tp_prefix_pull_d ω H Q F h T V ∧ Tp_prefix_pull_d ω H Q F h S U := by
  let Z := ZFC.models_zf_l CM
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  obtain_dep ⟨A,pow⟩ := ZF.exists_powerSet Z F
  obtain_dep ⟨B',prod⟩ := ZF.exists_cartesianProduct Z I A A
  let ρ : Env M 13 := ⟨fun i => [ω,B,L,F,H,Q,T,S,o,d,n,E,D].get i,fun _ => ω⟩
  let φ : BinarySchema 13 := {
    code := closedₛ cr_task_pair_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
      (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 1) .newest }
  have sat c p : φ.denote ρ c p ↔ Cr_task_pair_d Z ω B L F H Q T S o d n E D c p := readₛ cr_task_pair_sat_l Z ..
  obtain_dep ⟨J,fJ,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := X) (Y := B') (fun c cX => by
    obtain_dep ⟨e,ec⟩ := KP.exists_singleton kp c
    obtain_dep ⟨f,ff,read,lip⟩ := rc_task_map_l Z ba r ow zero cX sd ec idx
    obtain_dep ⟨h,hm,eval⟩ := pf_map_exists_l Z ba words ff (fun x x' y y' n xy x'y' => lip x x' y y' xy x'y' n)
    obtain_dep ⟨V,tr,pull⟩ := tp_prefix_pull_l Z hm words space pos
    obtain_dep ⟨U,sr,pull'⟩ := tp_prefix_pull_l Z hm words space neg
    obtain_dep ⟨p,vp⟩ := I.total V U
    exact ⟨p,(prod p).mpr ⟨V,(pow V).mpr tr.1,U,(pow U).mpr sr.1,vp⟩,(sat c p).mpr
      ⟨V,U,e,f,h,vp,ec,fn0_of_function_l kp ff,fun x y => (read x y).trans (and_congr_right fun _ =>
        (rc_map_code_iff_l Z idx.slots).symm),⟨fn0_of_function_l kp hm.function,hm.length,hm.mono⟩,
          eval,tr,sr,pull,pull'⟩⟩)
  obtain_dep ⟨g,left⟩ := tp_left_l I Z prod
  obtain_dep ⟨J₀,f₀,left₀⟩ := ZF.fseq_compose_l I Z left.1 fJ
  obtain_dep ⟨J₁,f₁,right₁⟩ := tp_right_l I Z prod fJ
  obtain ⟨W₀,range₀⟩ := ZF.exists_range_of_setFunction Z I f₀.1 f₀.2.1
  obtain ⟨W₁,range₁⟩ := ZF.exists_range_of_setFunction Z I f₁.1 f₁.2.1
  obtain_dep ⟨W,un⟩ := KP.exists_unionOfTwo kp W₀ W₁
  have bound : M.CardinalLessOrEqual I X ω := ⟨E,idx.fixed⟩
  have small {J W} (fn : M.IsSetFunctionFromTo I J X A) (ran : M.IsRangeOf I W J) : M.CardinalLessOrEqual I W ω := by
    have fr := fn0_function_l kp ((fn0_of_function_l kp fn).retarget_l (fun _ y xy => (ran y).mpr ⟨_,xy⟩))
    exact ZF.ordinal_image_bound_l I Z (ba.1.isOrdinal kp) bound fr fun y hy =>
      ((ran y).mp hy).imp fun x edge => ⟨fr.input_mem_of_pairMember edge,edge⟩
  have pick c p (cp : Rd_entry_d c p J) := (sat c p).mp (read c p cp)
  have legs {c p a b} (cp : Rd_entry_d c p J) (ab : KPair_d M p a b) :
      Rd_entry_d c a J₀ ∧ Rd_entry_d c b J₁ :=
    ⟨(left₀.2 c a).mpr ⟨p,cp,(left.2 p a).mpr ⟨fJ.output_mem_of_pairMember cp,b,ab⟩⟩,
      (right₁ c b).mpr ⟨p,a,cp,ab⟩⟩
  have pref {h} (p : Cr_prefix_d ω L h) : Pf_map_d I ω L h := ⟨fn0_function_l kp p.1,p.2.1,p.2.2⟩
  refine ⟨W,ZF.countable_union_two_l I Z ba.1 (small f₀ range₀) (small f₁ range₁) un,?_,?_⟩
  · intro u hu
    rcases (un u).mp hu with left | right
    · obtain_dep ⟨c,cu⟩ := (range₀ u).mp left
      obtain_dep ⟨p,_,cp⟩ := fJ.2.2 c (f₀.input_mem_of_pairMember cu)
      obtain_dep ⟨V,U,e,f,h,vu,_,_,_,pf,_,tree,_,pull,_⟩ := pick c p cp
      have eq := f₀.1.2 c V u (legs cp vu).1 cu
      exact ⟨h,pref pf,eq ▸ tree,.inl (eq ▸ pull)⟩
    · obtain_dep ⟨c,cu⟩ := (range₁ u).mp right
      obtain_dep ⟨p,_,cp⟩ := fJ.2.2 c (f₁.input_mem_of_pairMember cu)
      obtain_dep ⟨V,U,e,f,h,vu,_,_,_,pf,_,_,tree,_,pull⟩ := pick c p cp
      have eq := f₁.1.2 c U u (legs cp vu).2 cu
      exact ⟨h,pref pf,eq ▸ tree,.inr (eq ▸ pull)⟩
  · intro c cx
    obtain_dep ⟨p,_,cp⟩ := fJ.2.2 c cx
    obtain_dep ⟨V,U,e,f,h,vu,ec,ff,read,pf,eval,tv,tu,vT,uS⟩ := pick c p cp
    obtain_dep ⟨cv,cu⟩ := legs cp vu
    exact_pack ⟨V,U,e,f,h,(un V).mpr (.inl ((range₀ V).mpr ⟨c,cv⟩)),(un U).mpr (.inr ((range₁ U).mpr ⟨c,cu⟩)),
      ec,fn0_function_l kp ff,fun x y => (read x y).trans (and_congr_right fun _ => rc_map_code_iff_l Z idx.slots),
      pref pf,eval,tv,tu,vT,uS⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableTemplateFamily

section _merged_1_CountableSharpTemplateTrees
/-! # 相对实数量词模板的同一对正负测度树 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一个实际测度池为任一相对构造参数及其全部实数量词模板提供正负树。
    固定非解析检验集也属于这些参数。 -/
theorem cr_lr_template_trees_l {ω η o κ δ ζ m β : M.Domain}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η) (empty : ∀ x, ¬ M.mem x o)
    (row : Rd_entry_d o κ η) (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m) (acc : Acc M.mem m)
    (δκ : M.mem δ κ) (wd : Woodin_d I δ) (ζδ : M.mem ζ δ) (wdζ : Woodin_d I ζ)
    (wβ : M.mem ω β) (βζ : M.mem β ζ) :
    ∃ B K P τ χ H Y F L T S U E J, Baire_d I ω B ∧ Tc_d B K ∧
      M.IsPowerSetOf P ω ∧ M.IsCardinalOf I τ P ∧ M.IsHartogsNumber I χ τ ∧
      M.IsCartesianProduct I Y ω H ∧ Fseq_space_d I ω Y F ∧ Fseq_space_d I ω ω L ∧
      Tree_d F T ∧ Tree_d F S ∧ M.CardinalLessOrEqual I U ω ∧
      (∀ V, M.mem V U → ∃ n X, M.mem n ω ∧ M.IsFunctionSpace I X n H ∧
        FilterZF.Maximal_d (ℳ := M) X V ∧ Ed_complete_d χ X V) ∧
      (∀ V, M.mem V U → ∃ n X, M.mem n ω ∧ M.IsFunctionSpace I X n H ∧
        FilterZF.Maximal_d (ℳ := M) X V ∧ Ed_complete_d β X V) ∧
      Rq_complete_pool_d ω H β U ∧ M.CardinalLessOrEqual I L ω ∧ Npair_d I ω J ∧
      La_d K E ∧ M.MemberSubset E B ∧ ¬ An_d I ω L B J E ∧
      ∀ A, La_d K A → M.MemberSubset A B →
        ∃ D g T' S' C Tₐ Sₐ, La_d K D ∧ M.MemberSubset D B ∧ Rt_codes_d I ω B A D ∧
          Pf_map_d I ω L g ∧ Tree_d F T' ∧ Tree_d F S' ∧
          Tp_prefix_pull_d ω H Y F g T T' ∧ Tp_prefix_pull_d ω H Y F g S S' ∧
          (∀ r, Fn0_d ω ω r →
            (Tp_projection_d I ω ω Y F T' r ↔ M.mem r D) ∧
            (Tp_projection_d I ω ω Y F S' r ↔ ¬ M.mem r D) ∧
            (Td_measured_projection_d ω H Y T' U r ↔ M.mem r D) ∧
            (Td_measured_projection_d ω H Y S' U r ↔ ¬ M.mem r D)) ∧
          M.CardinalLessOrEqual I C ω ∧
          (∀ V, M.mem V C → Tree_d F V ∧ ∀ x,
            Tp_projection_d I ω ω Y F V x → Td_measured_projection_d ω H Y V U x) ∧
          M.mem Tₐ C ∧ M.mem Sₐ C ∧
          (∀ x, M.mem x A ↔ Tp_projection_d I ω ω Y F Tₐ x) ∧
          (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Y F Tₐ x ↔ ¬ Tp_projection_d I ω ω Y F Sₐ x)) ∧
          ∀ d (φ : Rt_form_m d), ∃ h V W, M.mem V C ∧ M.mem W C ∧ Pf_map_d I ω L h ∧ Tree_d F V ∧ Tree_d F W ∧
            Tp_prefix_pull_d ω H Y F h T' V ∧ Tp_prefix_pull_d ω H Y F h S' W ∧
            (∀ b, Fn0_d ω ω b →
              (Tp_projection_d I ω ω Y F V b ↔ ¬ Tp_projection_d I ω ω Y F W b) ∧
              (Td_measured_projection_d ω H Y V U b ↔ Tp_projection_d I ω ω Y F V b) ∧
              (Td_measured_projection_d ω H Y W U b ↔ Tp_projection_d I ω ω Y F W b)) ∧
            ∀ (v : Fin d → M.Domain), (∀ i, M.mem (v i) B) → ∃ s b,
              Wt_seq_d I v s ∧ M.mem b B ∧ Rs_pack_d I ω s b ∧
              (Tp_projection_d I ω ω Y F V b ↔ Rt_truth_d A B φ v) ∧
              (Tp_projection_d I ω ω Y F W b ↔ ¬ Rt_truth_d A B φ v) ∧
              (Td_measured_projection_d ω H Y V U b ↔ Rt_truth_d A B φ v) ∧
              (Td_measured_projection_d ω H Y W U b ↔ ¬ Rt_truth_d A B φ v) := by
  obtain_dep ⟨B,K,P,τ,χ,H,Y,F,L,T,S,U,ba,tc,pow,card,bound,pair,space,words,tree,tree',small,pool,high,repr⟩ :=
    cr_lr_measured_trees_l CM hw seq empty row under meas acc δκ wd ζδ wdζ wβ βζ
  obtain_dep ⟨L₀,J,E,finite,cnt,np,hE,eB,no⟩ := lr_nonanalytic_diagonal_l Z ba tc
  have eq := Z.1.eq_of_same_members L₀ L fun x => (finite x).trans (words x).symm
  subst L₀
  have complete : Rq_complete_pool_d ω H β U := fun V hv => by
    obtain_dep ⟨n,X,nw,fn,u,c⟩ := high V hv
    exact_pack ⟨n,X,nw,(rq_words_l Z).mpr fn,u,c⟩
  refine_pack ⟨B,K,P,τ,χ,H,Y,F,L,T,S,U,E,J,ba,tc,pow,card,bound,pair,space,words,tree,tree',small,pool,high,
    complete,cnt,np,hE,eB,no,?_⟩
  intro A hA aB
  obtain_dep ⟨D,hD,sub,codes⟩ := rt_query_set_l CM ba tc hA
  obtain_dep ⟨g,T',S',map,tr,sr,pull,pull',truth⟩ := repr D sub hD
  obtain_dep ⟨_,Tₐ,Sₐ,_,ta,sa,_,_,readA⟩ := repr A aB hA
  let kp := ZF.modelsKP Z
  have data := codes
  obtain_dep ⟨V₀,o₀,d₀,n₀,E₀,G₀,r₀,wo₀,empty₀,sd₀,index₀,templates⟩ := data
  obtain_dep ⟨C₀,cC,all,select⟩ := cr_task_family_l CM ba r₀ wo₀ empty₀ sd₀ index₀ words space tr sr
  let v : Fin 2 → M.Domain := Fin.cases Tₐ (fun _ => Sₐ)
  obtain_dep ⟨X,fin,read⟩ := ZF.finite_params_l I Z hw v
  obtain_dep ⟨C,join⟩ := KP.exists_unionOfTwo kp C₀ X
  have into x (hx : M.mem x C₀) : M.mem x C := (join x).mpr (.inl hx)
  have add i : M.mem (v i) C := (join _).mpr (.inr ((read _).mpr ⟨i,rfl⟩))
  have exactA x : M.mem x A ↔ Tp_projection_d I ω ω Y F Tₐ x := by
    exact ⟨fun h => (readA x (fn0_of_function_l kp ((ba.2 x).mp (aB x h)))).1.mpr h,
      fun h => (readA x (fn0_of_function_l kp (h.elim fun _ p => p.2.2.1))).1.mp h⟩
  have comp x (fx : Fn0_d ω ω x) : Tp_projection_d I ω ω Y F Tₐ x ↔ ¬ Tp_projection_d I ω ω Y F Sₐ x :=
    (readA x fx).1.trans (Classical.not_not.symm.trans (not_congr (readA x fx).2.1.symm))
  refine_pack ⟨D,g,T',S',C,Tₐ,Sₐ,hD,sub,codes,map,tr,sr,pull,pull',truth,
    ZF.countable_union_two_l I Z hw cC (ZF.finite_countable_l I Z hw fin) join,?_,
    add 0,add 1,exactA,comp,?_⟩
  · intro V vC
    rcases (join V).mp vC with h | h
    · obtain_dep ⟨h,hm,vt,side⟩ := all V h
      refine ⟨vt,fun x hx => ?_⟩
      have fx := fn0_of_function_l kp (hx.elim fun _ h => h.2.2.1)
      obtain_dep ⟨y,fy,eval⟩ := hm.eval_exists_l Z hw words fx
      obtain_dep ⟨tp,tn,mp,mn⟩ := truth y fy
      rcases side with a | b
      · exact (a.measured_l Z hm hw words space pair fx fy eval).mpr
          (mp.mpr (tp.mp ((a.projection_l Z hm hw words space pair fx fy eval).mp hx)))
      · exact (b.measured_l Z hm hw words space pair fx fy eval).mpr
          (mn.mpr (tn.mp ((b.projection_l Z hm hw words space pair fx fy eval).mp hx)))
    · obtain ⟨i,rfl⟩ := (read V).mp h
      have positive {T X : M.Domain} (tree : Tree_d F T)
          (test : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Y F T x ↔ M.mem x X) ∧
            (Td_measured_projection_d ω H Y T U x ↔ M.mem x X)) :
          Tree_d F T ∧ ∀ x, Tp_projection_d I ω ω Y F T x → Td_measured_projection_d ω H Y T U x := by
        refine ⟨tree,fun x hx => ?_⟩
        obtain_dep ⟨hp,hm⟩ := test x (fn0_of_function_l kp (hx.elim fun _ h => h.2.2.1))
        exact hm.mpr (hp.mp hx)
      exact Fin.cases (positive ta fun x fx => ⟨(readA x fx).1,(readA x fx).2.2.1⟩)
        (fun _ => ⟨sa,fun x hx => by
          obtain_dep ⟨_,neg,_,mneg⟩ := readA x (fn0_of_function_l kp (hx.elim fun _ h => h.2.2.1))
          exact mneg.mpr (neg.mp hx)⟩) i
  intro d φ
  obtain_dep ⟨c,e₀,f₀,cf,e₀c,_,links₀,_,read⟩ := templates d φ
  obtain_dep ⟨V,W,e,f,h,vC,wC,ec,fn,links,hm,eval,hV,hW,pV,pW⟩ := select c cf
  have eq := Z.1.eq_of_same_members e e₀ fun x => (ec x).trans (e₀c x).symm
  have view {b r} (fb : Fn0_d ω ω b) (fr : Fn0_d ω ω r) (ev : Pf_eval_d h b r) :
      (Tp_projection_d I ω ω Y F V b ↔ M.mem r D) ∧ (Tp_projection_d I ω ω Y F W b ↔ ¬ M.mem r D) ∧
      (Td_measured_projection_d ω H Y V U b ↔ M.mem r D) ∧ (Td_measured_projection_d ω H Y W U b ↔ ¬ M.mem r D) := by
    obtain_dep ⟨pos,neg,mp,mn⟩ := truth r fr
    exact ⟨(pV.projection_l Z hm hw words space pair fb fr ev).trans pos,
      (pW.projection_l Z hm hw words space pair fb fr ev).trans neg,
      (pV.measured_l Z hm hw words space pair fb fr ev).trans mp,
      (pW.measured_l Z hm hw words space pair fb fr ev).trans mn⟩
  refine_pack ⟨h,V,W,into V vC,into W wC,hm,hV,hW,pV,pW,?_,?_⟩
  · intro b fb
    obtain_dep ⟨r,fr,ev⟩ := hm.eval_exists_l Z hw words fb
    obtain_dep ⟨pos,neg,mp,mn⟩ := view fb fr ev
    exact ⟨pos.trans (Classical.not_not.symm.trans (not_congr neg).symm),mp.trans pos.symm,mn.trans neg.symm⟩
  · intro v vB
    obtain_dep ⟨s,b,ss,bB,pack,answer⟩ := read v vB
    obtain_dep ⟨r,rB,br⟩ := fn.2.2 b bB
    obtain_dep ⟨pos,neg,mp,mn⟩ := view (fn0_of_function_l kp ((ba.2 b).mp bB))
      (fn0_of_function_l kp ((ba.2 r).mp rB)) (eval b r br)
    have yes := answer r ((links₀ b r).mpr (eq ▸ (links b r).mp br))
    have no := not_congr yes
    exact_pack ⟨s,b,ss,bB,pack,pos.trans yes,neg.trans no,mp.trans yes,mn.trans no⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSharpTemplateTrees
