import YesMetaZFC.SetTheory.Descriptive.Coding.RootedMap
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackMeasures
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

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
  obtain ⟨A,pow⟩ := ZF.exists_powerSet Z F
  obtain ⟨B',prod⟩ := ZF.exists_cartesianProduct Z I A A
  let ρ : Env M 13 := ⟨fun i => [ω,B,L,F,H,Q,T,S,o,d,n,E,D].get i,fun _ => ω⟩
  let φ : BinarySchema 13 := {
    code := closedₛ cr_task_pair_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
      (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 1) .newest }
  have sat c p : φ.denote ρ c p ↔ Cr_task_pair_d Z ω B L F H Q T S o d n E D c p := readₛ cr_task_pair_sat_l Z ..
  obtain ⟨J,fJ,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := X) (Y := B') (fun c cX => by
    obtain ⟨e,ec⟩ := KP.exists_singleton kp c
    obtain ⟨f,ff,read,lip⟩ := rc_task_map_l Z ba r ow zero cX sd ec idx
    obtain ⟨h,hm,eval⟩ := pf_map_exists_l Z ba words ff (fun x x' y y' n xy x'y' => lip x x' y y' xy x'y' n)
    obtain ⟨V,tr,pull⟩ := tp_prefix_pull_l Z hm words space pos
    obtain ⟨U,sr,pull'⟩ := tp_prefix_pull_l Z hm words space neg
    obtain ⟨p,vp⟩ := I.total V U
    exact ⟨p,(prod p).mpr ⟨V,(pow V).mpr tr.1,U,(pow U).mpr sr.1,vp⟩,(sat c p).mpr
      ⟨V,U,e,f,h,vp,ec,fn0_of_function_l kp ff,fun x y => (read x y).trans (and_congr_right fun _ =>
        (rc_map_code_iff_l Z idx.slots).symm),⟨fn0_of_function_l kp hm.function,hm.length,hm.mono⟩,
          eval,tr,sr,pull,pull'⟩⟩)
  obtain ⟨g,left⟩ := tp_left_l I Z prod
  obtain ⟨J₀,f₀,left₀⟩ := ZF.fseq_compose_l I Z left.1 fJ
  obtain ⟨J₁,f₁,right₁⟩ := tp_right_l I Z prod fJ
  obtain ⟨W₀,range₀⟩ := ZF.exists_range_of_setFunction Z I f₀.1 f₀.2.1
  obtain ⟨W₁,range₁⟩ := ZF.exists_range_of_setFunction Z I f₁.1 f₁.2.1
  obtain ⟨W,un⟩ := KP.exists_unionOfTwo kp W₀ W₁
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
    · obtain ⟨c,cu⟩ := (range₀ u).mp left
      obtain ⟨p,_,cp⟩ := fJ.2.2 c (f₀.input_mem_of_pairMember cu)
      obtain ⟨V,U,e,f,h,vu,_,_,_,pf,_,tree,_,pull,_⟩ := pick c p cp
      have eq := f₀.1.2 c V u (legs cp vu).1 cu
      exact ⟨h,pref pf,eq ▸ tree,.inl (eq ▸ pull)⟩
    · obtain ⟨c,cu⟩ := (range₁ u).mp right
      obtain ⟨p,_,cp⟩ := fJ.2.2 c (f₁.input_mem_of_pairMember cu)
      obtain ⟨V,U,e,f,h,vu,_,_,_,pf,_,_,tree,_,pull⟩ := pick c p cp
      have eq := f₁.1.2 c U u (legs cp vu).2 cu
      exact ⟨h,pref pf,eq ▸ tree,.inr (eq ▸ pull)⟩
  · intro c cx
    obtain ⟨p,_,cp⟩ := fJ.2.2 c cx
    obtain ⟨V,U,e,f,h,vu,ec,ff,read,pf,eval,tv,tu,vT,uS⟩ := pick c p cp
    obtain ⟨cv,cu⟩ := legs cp vu
    exact ⟨V,U,e,f,h,(un V).mpr (.inl ((range₀ V).mpr ⟨c,cv⟩)),(un U).mpr (.inr ((range₁ U).mpr ⟨c,cu⟩)),
      ec,fn0_function_l kp ff,fun x y => (read x y).trans (and_congr_right fun _ => rc_map_code_iff_l Z idx.slots),
      pref pf,eval,tv,tu,vT,uS⟩

end YesMetaZFC.SetTheory.Stationary
