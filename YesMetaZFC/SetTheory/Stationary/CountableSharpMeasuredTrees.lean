import YesMetaZFC.SetTheory.Stationary.CountableSharpInitialTrees
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsorption
import YesMetaZFC.SetTheory.Stationary.CountableLimitBlueprint
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedMap
import YesMetaZFC.Model.SetTheory.Internal.FormulaFiniteRank
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 实数 sharp 的两棵实际测度表示树 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 相对可构造实数集规约到同一个实际 sharp 决定集。 -/
noncomputable def Cr_lr_reduction_d (I₀ : kpair_convention_l.Interpretation M) (ω A D : M.Domain) : Prop :=
  ∃ K, Tc_d A K ∧ ∀ B, M.MemberSubset B A → La_d K B →
    ∃ f, M.IsSetFunctionFromTo I₀ f A A ∧
      (∀ x x' y y' h, Rd_entry_d x y f → Rd_entry_d x' y' f → M.mem h ω →
        (∀ i, M.mem i h → ∀ v, Rd_entry_d i v x ↔ Rd_entry_d i v x') →
        ∀ i, M.mem i h → ∀ v, Rd_entry_d i v y ↔ Rd_entry_d i v y') ∧
      ∀ x y, Rd_entry_d x y f → ((∃ j, Rc_read_d I₀ ω y j ∧ M.mem j D) ↔ M.mem x B)

/-- 从同一 Woodin 序列、单塔及坍缩高度构造实数 sharp 的实际正负测度表示。
    共用可数池同时在地面连续统后继和指定的 β 上完备。相对可构造实数集由同长前缀的
    实际函数规约到这两棵树的投影。 -/
theorem cr_sharp_measured_trees_l {ω η o κ δ ζ m β : M.Domain}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η) (empty : ∀ x, ¬ M.mem x o)
    (row : Rd_entry_d o κ η) (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m) (acc : Acc M.mem m)
    (δκ : M.mem δ κ) (wd : Woodin_d I δ) (ζδ : M.mem ζ δ) (wdζ : Woodin_d I ζ)
    (wβ : M.mem ω β) (βζ : M.mem β ζ) :
    ∃ A α D P τ χ H Y F T S U_t, Baire_d I ω A ∧ Cr_sharp_club_d Z ω A α D ∧
      M.IsPowerSetOf P ω ∧ M.IsCardinalOf I τ P ∧ M.IsHartogsNumber I χ τ ∧
      M.IsCartesianProduct I Y ω H ∧ Fseq_space_d I ω Y F ∧ Tree_d F T ∧ Tree_d F S ∧
      M.CardinalLessOrEqual I U_t ω ∧
      (∀ U, M.mem U U_t → ∃ n X, M.mem n ω ∧ M.IsFunctionSpace I X n H ∧
        FilterZF.Maximal_d (ℳ := M) X U ∧ Ed_complete_d χ X U) ∧
      (∀ U, M.mem U U_t → ∃ n X, M.mem n ω ∧ M.IsFunctionSpace I X n H ∧
        FilterZF.Maximal_d (ℳ := M) X U ∧ Ed_complete_d β X U) ∧
      Cr_lr_reduction_d I ω A D ∧
      ∀ x, Fn0_d ω ω x →
        (Tp_projection_d I ω ω Y F T x ↔ ∃ y, Rc_read_d I ω x y ∧ M.mem y D) ∧
        (Tp_projection_d I ω ω Y F S x ↔ ¬ ∃ y, Rc_read_d I ω x y ∧ M.mem y D) ∧
        (Tp_projection_d I ω ω Y F T x ↔ Td_measured_projection_d ω H Y T U_t x) ∧
        (Tp_projection_d I ω ω Y F S x ↔ Td_measured_projection_d ω H Y S U_t x) := by
  obtain_dep ⟨P,Q,A,α,D,H,Y,F,T,S,Vδ,rδ,ps₀,ord,O,ba,sharp,_,κα,αm,regα,_,_,pair,words,tp,tn,pδ,qδ,hδ,yδ,fδ,tδ,sδ,
    force,source,truth,coverage⟩ := cr_collapse_trees_l CM hw seq empty row under meas acc δκ wd ζδ
  obtain_dep ⟨W,c,R,_,start⟩ := source
  have ready := start wdζ wβ βζ
  obtain_dep ⟨P',τ,χ,H₂,Y₂,F₂,T₂,S₂,U_t,towers,_⟩ := Cr_generic_source_d.absorption_l CM hw ready
  have exactness x (fx : Fn0_d ω ω x) := by
    obtain_dep ⟨p₀,p₁,m₀,m₁⟩ := towers.exactness x fx
    exact And.intro (p₀.symm.trans (truth x fx).1) (And.intro (p₁.symm.trans (truth x fx).2) (And.intro m₀ m₁))
  refine_pack ⟨A,α,D,P',τ,χ,H₂,Y₂,F₂,T₂,S₂,U_t,ba,sharp,towers.power,towers.cardinal,towers.bound,
    towers.pair,towers.words,towers.positive,towers.negative,towers.countable,towers.measures,towers.specified,?_,exactness⟩
  obtain_dep ⟨K,tc⟩ := ZF.tc_exists_l I Z A
  obtain_dep ⟨w,V,hw₀,wκ,regκ,strκ,rκ,_⟩ := seq.woodin o κ row
  have wω := Z.1.eq_of_same_members w ω (fun x => ⟨hw₀.2 ω hw.1 x,hw.2 w hw₀.1 x⟩)
  subst w
  have wα := regα.isCardinal.1.transitive κ κα ω wκ
  have wV := ZF.v_ordinal_mem_l I Z rκ wκ
  have aV := ZF.v_function_space_mem_l I Z rκ regκ.isLimitOrdinal wV (fun _ h => h) ba.2
  obtain_dep ⟨μ,μκ,f,size⟩ := ZFC.inaccessible_member_small_l CM hw wκ regκ strκ rκ aV
  have μα := regα.isCardinal.1.transitive κ κα μ μκ
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) hw).mp (acc.inv (meas.1.1.transitive α αm ω wα))
  have real x (_ : La_d K x) : Fn0_d ω ω x ↔ M.mem x A :=
    ⟨fun h => (ba.2 x).mpr (fn0_function_l (ZF.modelsKP Z) h),
      fun h => fn0_of_function_l (ZF.modelsKP Z) ((ba.2 x).mp h)⟩
  obtain_dep ⟨D₀,_,family⟩ := cr_measured_sharp_family_l CM hw std tc real meas
    (meas.1.1.transitive α αm μ μα) ⟨f,size⟩
  obtain_dep ⟨sharp₀,_,J,tasks,terms⟩ := family α αm wα regα μα
  have eq := Cr_sharp_club_d.eq_l Z regα sharp₀ sharp
  subst D₀
  refine ⟨K,tc,fun B sub con => ?_⟩
  obtain_dep ⟨a,n,r,nw,query⟩ := (terms B sub con).2
  obtain_dep ⟨_,_,_,map,graph⟩ := bp_pack_map_l Z ba r
  let kp := ZF.modelsKP Z
  obtain_dep ⟨o₀,empty,ow⟩ := hw.1.1
  have lim : M.IsLimitOrdinal ω := ⟨hw.isOrdinal kp,⟨o₀,ow⟩,fun k kw => by
    obtain_dep ⟨l,kl,lw⟩ := hw.1.2 k kw
    exact ⟨l,lw,kl.predecessor_mem⟩⟩
  obtain ⟨V₀,rV₀⟩ := ZF.v_exists_l I Z lim.1
  obtain_dep ⟨x,id⟩ := ZF.exists_identityBijection Z I ω
  obtain_dep ⟨_,_,_,j₀,_,_,_,_,task₀,jJ₀,_⟩ := query x ((ba.2 x).mpr id.1.1)
  obtain_dep ⟨_,_,_,codes,_,ct,NJ⟩ := tasks
  obtain_dep ⟨c',c'N,_,_,jp⟩ := (NJ j₀).mp jJ₀
  obtain_dep ⟨a',a'C,_,_,cn⟩ := (ct c').mp c'N
  obtain_dep ⟨c,ac,jc⟩ := task₀
  have eq := (kpair_injective_l M jc jp).1
  subst c'
  have eq := (kpair_injective_l M ac cn).1
  subst a'
  obtain_dep ⟨_,_,_,formula⟩ := (codes a).mp a'C
  have aV₀ := sformula_finite_rank_l Z hw rV₀ formula
  have cV₀ := ZF.v_kpair_mem_l Z lim rV₀ aV₀ (ZF.v_ordinal_mem_l I Z rV₀ nw) ac
  obtain_dep ⟨d,hd⟩ := KP.exists_singleton kp o₀
  obtain_dep ⟨e,he⟩ := KP.exists_singleton kp c
  obtain_dep ⟨_,E,L,ix⟩ := rc_index_exists_l CM hw rV₀ ow
  obtain_dep ⟨g,fg,read,pre⟩ := rc_task_map_l Z ba rV₀ ow empty cV₀ hd he ix
  obtain_dep ⟨u,fu,compose⟩ := ZF.exists_compositionFunction Z I map.function fg
  refine ⟨u,fu,?_,fun x v xv => ?_⟩
  · intro x x' y y' h xy xy' hh agree
    obtain_dep ⟨_,b,xb,by₀⟩ := (compose x y).mp xy
    obtain_dep ⟨_,b',xb',by₁⟩ := (compose x' y').mp xy'
    exact pre b b' y y' by₀ by₁ h hh (map.same_length x x' b b' xb xb' h hh agree)
  · have hx := fu.input_mem_of_pairMember xv
    obtain_dep ⟨q,b,p,j,hq,pack,bA,hp,task,_,h⟩ := query x hx
    obtain_dep ⟨p',j',y,hp',hj',root⟩ := rc_task_code_l Z hw rV₀ ow empty cV₀ hd he ix
      (fn0_of_function_l kp ((ba.2 b).mp bA))
    have eq := hp.unique_l I Z.1 hp'
    subst p'
    obtain_dep ⟨c',ac',jc'⟩ := task
    have eq := kpair_unique_l M Z.1 ac ac'
    subst c'
    have eq := kpair_unique_l M Z.1 jc' hj'
    subst j'
    have xb := graph x hx q b hq pack
    have xy := (compose x y).mpr ⟨hx,b,xb,(read b y).mpr ⟨bA,j,root⟩⟩
    have eq := fu.1.2 x v y xv xy
    subst v
    exact ⟨fun ⟨j',h',dj'⟩ => h.mp ((root.read.unique_l Z h').symm ▸ dj'),fun hx => ⟨j,root.read,h.mpr hx⟩⟩

end YesMetaZFC.SetTheory.Stationary
