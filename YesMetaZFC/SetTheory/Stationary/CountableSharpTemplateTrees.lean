import YesMetaZFC.SetTheory.Stationary.CountableSharpPullback
import YesMetaZFC.SetTheory.Stationary.CountableTemplateFamily
import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSet
import YesMetaZFC.SetTheory.InnerModel.Relative.AnalyticDiagonal
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests

/-! # 相对实数量词模板的同一对正负测度树 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨B,K,P,τ,χ,H,Y,F,L,T,S,U,ba,tc,pow,card,bound,pair,space,words,tree,tree',small,pool,high,repr⟩ :=
    cr_lr_measured_trees_l CM hw seq empty row under meas acc δκ wd ζδ wdζ wβ βζ
  obtain ⟨L₀,J,E,finite,cnt,np,hE,eB,no⟩ := lr_nonanalytic_diagonal_l Z ba tc
  have eq := Z.1.eq_of_same_members L₀ L fun x => (finite x).trans (words x).symm
  subst L₀
  have complete : Rq_complete_pool_d ω H β U := fun V hv => by
    obtain ⟨n,X,nw,fn,u,c⟩ := high V hv
    exact ⟨n,X,nw,(rq_words_l Z).mpr fn,u,c⟩
  refine ⟨B,K,P,τ,χ,H,Y,F,L,T,S,U,E,J,ba,tc,pow,card,bound,pair,space,words,tree,tree',small,pool,high,
    complete,cnt,np,hE,eB,no,?_⟩
  intro A hA aB
  obtain ⟨D,hD,sub,codes⟩ := rt_query_set_l CM ba tc hA
  obtain ⟨g,T',S',map,tr,sr,pull,pull',truth⟩ := repr D sub hD
  obtain ⟨_,Tₐ,Sₐ,_,ta,sa,_,_,readA⟩ := repr A aB hA
  let kp := ZF.modelsKP Z
  have data := codes
  obtain ⟨V₀,o₀,d₀,n₀,E₀,G₀,r₀,wo₀,empty₀,sd₀,index₀,templates⟩ := data
  obtain ⟨C₀,cC,all,select⟩ := cr_task_family_l CM ba r₀ wo₀ empty₀ sd₀ index₀ words space tr sr
  let v : Fin 2 → M.Domain := Fin.cases Tₐ (fun _ => Sₐ)
  obtain ⟨X,fin,read⟩ := ZF.finite_params_l I Z hw v
  obtain ⟨C,join⟩ := KP.exists_unionOfTwo kp C₀ X
  have into x (hx : M.mem x C₀) : M.mem x C := (join x).mpr (.inl hx)
  have add i : M.mem (v i) C := (join _).mpr (.inr ((read _).mpr ⟨i,rfl⟩))
  have exactA x : M.mem x A ↔ Tp_projection_d I ω ω Y F Tₐ x := by
    exact ⟨fun h => (readA x (fn0_of_function_l kp ((ba.2 x).mp (aB x h)))).1.mpr h,
      fun h => (readA x (fn0_of_function_l kp (h.elim fun _ p => p.2.2.1))).1.mp h⟩
  have comp x (fx : Fn0_d ω ω x) : Tp_projection_d I ω ω Y F Tₐ x ↔ ¬ Tp_projection_d I ω ω Y F Sₐ x :=
    (readA x fx).1.trans (Classical.not_not.symm.trans (not_congr (readA x fx).2.1.symm))
  refine ⟨D,g,T',S',C,Tₐ,Sₐ,hD,sub,codes,map,tr,sr,pull,pull',truth,
    ZF.countable_union_two_l I Z hw cC (ZF.finite_countable_l I Z hw fin) join,?_,
    add 0,add 1,exactA,comp,?_⟩
  · intro V vC
    rcases (join V).mp vC with h | h
    · obtain ⟨h,hm,vt,side⟩ := all V h
      refine ⟨vt,fun x hx => ?_⟩
      have fx := fn0_of_function_l kp (hx.elim fun _ h => h.2.2.1)
      obtain ⟨y,fy,eval⟩ := hm.eval_exists_l Z hw words fx
      obtain ⟨tp,tn,mp,mn⟩ := truth y fy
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
        obtain ⟨hp,hm⟩ := test x (fn0_of_function_l kp (hx.elim fun _ h => h.2.2.1))
        exact hm.mpr (hp.mp hx)
      exact Fin.cases (positive ta fun x fx => ⟨(readA x fx).1,(readA x fx).2.2.1⟩)
        (fun _ => ⟨sa,fun x hx => by
          obtain ⟨_,neg,_,mneg⟩ := readA x (fn0_of_function_l kp (hx.elim fun _ h => h.2.2.1))
          exact mneg.mpr (neg.mp hx)⟩) i
  intro d φ
  obtain ⟨c,e₀,f₀,cf,e₀c,_,links₀,_,read⟩ := templates d φ
  obtain ⟨V,W,e,f,h,vC,wC,ec,fn,links,hm,eval,hV,hW,pV,pW⟩ := select c cf
  have eq := Z.1.eq_of_same_members e e₀ fun x => (ec x).trans (e₀c x).symm
  have view {b r} (fb : Fn0_d ω ω b) (fr : Fn0_d ω ω r) (ev : Pf_eval_d h b r) :
      (Tp_projection_d I ω ω Y F V b ↔ M.mem r D) ∧ (Tp_projection_d I ω ω Y F W b ↔ ¬ M.mem r D) ∧
      (Td_measured_projection_d ω H Y V U b ↔ M.mem r D) ∧ (Td_measured_projection_d ω H Y W U b ↔ ¬ M.mem r D) := by
    obtain ⟨pos,neg,mp,mn⟩ := truth r fr
    exact ⟨(pV.projection_l Z hm hw words space pair fb fr ev).trans pos,
      (pW.projection_l Z hm hw words space pair fb fr ev).trans neg,
      (pV.measured_l Z hm hw words space pair fb fr ev).trans mp,
      (pW.measured_l Z hm hw words space pair fb fr ev).trans mn⟩
  refine ⟨h,V,W,into V vC,into W wC,hm,hV,hW,pV,pW,?_,?_⟩
  · intro b fb
    obtain ⟨r,fr,ev⟩ := hm.eval_exists_l Z hw words fb
    obtain ⟨pos,neg,mp,mn⟩ := view fb fr ev
    exact ⟨pos.trans (Classical.not_not.symm.trans (not_congr neg).symm),mp.trans pos.symm,mn.trans neg.symm⟩
  · intro v vB
    obtain ⟨s,b,ss,bB,pack,answer⟩ := read v vB
    obtain ⟨r,rB,br⟩ := fn.2.2 b bB
    obtain ⟨pos,neg,mp,mn⟩ := view (fn0_of_function_l kp ((ba.2 b).mp bB))
      (fn0_of_function_l kp ((ba.2 r).mp rB)) (eval b r br)
    have yes := answer r ((links₀ b r).mpr (eq ▸ (links b r).mp br))
    have no := not_congr yes
    exact ⟨s,b,ss,bB,pack,pos.trans yes,neg.trans no,mp.trans yes,mn.trans no⟩

end YesMetaZFC.SetTheory.Stationary
