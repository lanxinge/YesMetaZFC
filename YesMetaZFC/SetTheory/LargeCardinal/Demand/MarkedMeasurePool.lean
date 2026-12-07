import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedSeedMeasure
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyCriticalBudget

/-! # 共用有限复制表上的实际可数测度池 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 派生测度只读取末字母的固定复制行及该词的种子，不量化无限标记延长。 -/
set_predicate Td_measure_row_d / td_measure_row_m (o L Y J A s U) in M using Z, Z.1, I :=
  ⟪∃ n l v q j b c r H S Q G g D a A₁,
    KP.succ0_sat_l(l,n) ∧ Fn0_d(l,Y,s) ∧ rd_entry0_sat_l(n,v,s) ∧ kpair0_sat_l(v,q,j) ∧
    rd_entry0_sat_l(q,b,L) ∧ kpair0_sat_l(b,c,r) ∧ Rd_quad_d(r,H,S,Q,G) ∧
    it_map_sat_l(G,o,j,g) ∧ (∀ x, x ∈ D ↔ Fn0_d(l,A,x)) ∧ Fn0_d(l,A₁,a) ∧
    (∀ m y, rd_entry0_sat_l(m,y,a) ↔ m ∈ l ∧ td_seed_coordinate_sat_l(Y,J,s,G,j,m,y)) ∧
    ed_filter_sat_l(g,a,D,U)⟫

/-- 原复制中求得的种子，在末标记的有限复制图上逐坐标有同一取值。 -/
theorem Td_seed_measure_d.row_l
    {ω o L Y J A s h U n l v q j H Q' G' T Q G E g D D' a A₁ R V : M.Domain}
    (hw : M.IsOmega ω) (lw : M.mem l ω)
    (cut : Td_mark_work_d L h H Q' G' T Q G E) (fh : M.IsSetFunction I h)
    (sh : M.MemberSubset s h) (nl : M.SuccessorOf l n) (fs : Fn0_d l Y s)
    (nv : Rd_entry_d n v s) (vq : KPair_d M v q j) (hg : It_map_d G' o j g)
    (seed : Td_seed_sequence_d Y J h G' j l A₁ a) (measure : Td_seed_measure_d Z l A A₁ D D' g a R U V) :
    Td_measure_row_d Z o L Y J A s U := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨q',j',b,c,r,w,H₀,S₀,Q₀,G₀,vq',qb,bc,_,quad,jw,_,_,same⟩ :=
    cut.records n v (nv.elim fun p h => ⟨p,h.1,sh p h.2⟩)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vq vq'
  have sf := fn0_function_l kp fs
  have sr := (ds_restrict_iff_l I sf fh).mpr sh
  have word x := (measure.words x).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  refine_pack ⟨n,l,v,_,_,b,c,r,H₀,S₀,Q₀,G₀,g,D,a,A₁,nl,fs,nv,vq,qb,bc,quad,(same.maps o _ g jw).mp hg,
    word,seed.function,fun m y => (seed.coordinate m y).trans (and_congr_right fun hm => ?_),measure.decisions⟩
  have short k (km : M.SuccessorOf k m) : M.MemberSubset k l := fun x hx =>
    ((km x).mp hx).elim (fun xm => ((hw.isOrdinal kp).mem lw).transitive m hm x xm)
      (fun e => (Z.1.eq_of_same_members x m e).symm ▸ hm)
  constructor
  · rintro ⟨k,t,b₁,B,f,u,p,i,g₁,km,ft,th,tb,bf,mu,ui,ig,fy⟩
    have tf := fn0_function_l kp ft
    have ts := ds_prefix_mono_l I tf sf.1 ((ds_restrict_iff_l I tf fh).mpr th) sr (short k km)
    exact_pack ⟨k,t,b₁,B,f,u,p,i,g₁,km,ft,ts,tb,bf,mu,ui,(same.maps i _ g₁ jw).mp ig,fy⟩
  · rintro ⟨k,t,b₁,B,f,u,p,i,g₁,km,ft,ts,tb,bf,mu,ui,ig,fy⟩
    exact_pack ⟨k,t,b₁,B,f,u,p,i,g₁,km,ft,fun x hx => sh x (ts x hx),tb,bf,mu,ui,(same.maps i _ g₁ jw).mpr ig,fy⟩

/-- 实际有限复制给每一行唯一的超滤。扩展原输入时可另选尾部。 -/
theorem Td_measure_row_d.eq_l
    {ω o L Y J A s h n l v q j H Q' G' T Q G E U₀ U₁ : M.Domain}
    (hw : M.IsOmega ω) (lw : M.mem l ω) (lf : M.IsSetFunction I L)
    (d : It_diagram_d I ω ω T Q' G') (cut : Td_mark_work_d L h H Q' G' T Q G E)
    (sh : M.MemberSubset s h) (nl : M.SuccessorOf l n) (fs : Fn0_d l Y s)
    (nv : Rd_entry_d n v s) (vq : KPair_d M v q j)
    (x : Td_measure_row_d Z o L Y J A s U₀) (y : Td_measure_row_d Z o L Y J A s U₁) : U₀ = U₁ := by
  let kp := ZF.modelsKP Z
  have sf := fn0_function_l kp fs
  obtain_dep ⟨q',j',b,c,r,w,H₁,S₁,Q₁,G₁,vq',qb,bc,_,quad,jw,_,_,same⟩ :=
    cut.records n v (nv.elim fun p h => ⟨p,h.1,sh p h.2⟩)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vq vq'
  have nw := hw.transitive kp l lw n nl.predecessor_mem
  have pull {U} (hU : Td_measure_row_d Z o L Y J A s U) :
      ∃ g D a A₁, It_map_d G' o j g ∧ (∀ x, M.mem x D ↔ Fn0_d l A x) ∧
        Td_seed_sequence_d Y J s G' j l A₁ a ∧ Ed_filter_d I g a D U := by
    obtain_dep ⟨n',l',v',q₀,i,b',c',r',H₀,S₀,Q₀,G₀,g,D,a,A₁,nl',fs',nv',vq₀,qb',bc',quad',hg,words,fn,coord,hu⟩ := hU
    have le := sf.2.1.eq Z.1 (fn0_function_l kp fs').2.1
    subst l'
    have ne := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal kp).mem nw) nl nl'
    subst n'
    have ve := sf.1.2 n v v' nv nv'
    subst v'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vq' vq₀
    obtain rfl := lf.2 _ b b' qb qb'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M bc bc'
    obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := quad.unique_l quad'
    refine_pack ⟨g,D,a,A₁,(same.maps o _ g jw).mpr hg,words,⟨fn,?_⟩,hu⟩
    intro m x
    refine (coord m x).trans (and_congr_right fun _ => ?_)
    constructor <;> rintro ⟨k,t,b₁,C,f,u,p,i,g₁,km,ft,ts,tb,bf,mu,ui,ig,fx⟩
    · exact_pack ⟨k,t,b₁,C,f,u,p,i,g₁,km,ft,ts,tb,bf,mu,ui,(same.maps i _ g₁ jw).mpr ig,fx⟩
    · exact_pack ⟨k,t,b₁,C,f,u,p,i,g₁,km,ft,ts,tb,bf,mu,ui,(same.maps i _ g₁ jw).mp ig,fx⟩
  obtain_dep ⟨g,D,a,A₀,hg,words,seed,hx⟩ := pull x
  obtain_dep ⟨g',D',a',A₁,hg',words',seed',hy⟩ := pull y
  obtain rfl := d.map_unique_l Z hg hg'
  obtain rfl := Z.1.eq_of_same_members D D' fun x => (words x).trans (words' x).symm
  have ae : a = a' :=
    (fn0_function_l kp seed.function).1.1.eq_of_pairMember_iff Z.1
      (fn0_function_l kp seed'.function).1.1 fun m x => (seed.coordinate m x).trans (seed'.coordinate m x).symm
  exact ed_filter_unique_l I Z.1 hx (ae.symm ▸ hy)

/-- 零维词域恰是空图的单点集，主超滤对任意实际索引长度封闭。 -/
private theorem td_zero_measure_l {o A : M.Domain} (empty : ∀ x, ¬ M.mem x o) :
    ∃ D U, M.IsFunctionSpace I D o A ∧ FilterZF.Maximal_d (ℳ := M) D U ∧ ∀ κ, Ed_complete_d κ D U := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨D,point⟩ := KP.exists_singleton kp o
  obtain_dep ⟨U,one⟩ := KP.exists_singleton kp D
  have same {B : M.Domain} (sub : M.MemberSubset B D) (ne : ∃ x, M.mem x B) : B = D := by
    obtain_dep ⟨x,hx⟩ := ne
    have xo := (point x).mp (sub x hx)
    exact Z.1.eq_of_same_members B D fun y => ⟨sub y,fun hy => xo.trans ((point y).mp hy).symm ▸ hx⟩
  have space : M.IsFunctionSpace I D o A := by
    intro f
    constructor
    · intro hf
      have e := (point f).mp hf
      exact e.symm ▸ ds_empty_fun_l I empty
    · intro fn
      apply (point f).mpr
      exact Z.1.eq_of_same_members f o fun x => iff_of_false (fun hx => by
        obtain_dep ⟨i,y,iy⟩ := fn.1.1 x hx
        exact empty i (fn.input_mem_of_pairMember ⟨x,iy,hx⟩)) (empty x)
  have du := (one D).mpr rfl
  have od := (point o).mpr rfl
  refine ⟨D,U,space,⟨⟨fun B hB => ((one B).mp hB).symm ▸ fun _ h => h,du,?_,?_⟩,?_,?_⟩,?_⟩
  · intro B C bU bc cd
    have bo := ((one B).mp bU).symm ▸ od
    exact (one C).mpr (same cd ⟨o,bc o bo⟩)
  · intro B C bU cU
    exact ⟨D,du,((one B).mp bU).symm ▸ fun _ h => h,((one C).mp cU).symm ▸ fun _ h => h⟩
  · intro B bU
    exact ⟨o,((one B).mp bU).symm ▸ od⟩
  · intro G f proper _ B bg
    exact (one B).mpr (same (f.1 B bg) (proper B bg))
  · intro κ μ _ F _
    exact ⟨D,du,fun x => ⟨fun hx => ⟨hx,fun i hi B bU _ => ((one B).mp bU).symm ▸ hx⟩,And.left⟩⟩

structure Td_measure_pool_d (ω χ o L Y J A γ S F U₀ Uₚ : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I F S Uₚ
  members : ∀ U, M.mem U Uₚ ↔ (∃ s, Rd_entry_d s U F) ∨ U = U₀
  zero : ∃ D, M.IsFunctionSpace I D o A ∧ FilterZF.Maximal_d (ℳ := M) D U₀ ∧ ∀ κ, Ed_complete_d κ D U₀
  countable : M.CardinalLessOrEqual I Uₚ ω
  row : ∀ s U, Rd_entry_d s U F → Td_measure_row_d Z o L Y J A s U
  measures : ∀ s U, Rd_entry_d s U F →
    ∃ l D P₁ K R, Fn0_d l Y s ∧ M.IsFunctionSpace I D l A ∧ FilterZF.Maximal_d (ℳ := M) D U ∧
      Ed_complete_d χ D U ∧ Td_seed_section_d Z Y J s l A P₁ K γ R ∧ M.mem R U

  project : ∀ s t U V, Rd_entry_d s U F → Rd_entry_d t V F → M.MemberSubset s t →
    ∀ l k D H, Fn0_d l Y s → Fn0_d k Y t → M.IsFunctionSpace I D l A → M.IsFunctionSpace I H k A →
      ∀ B, M.MemberSubset B D → ∃ C,
        (∀ x, M.mem x C ↔ M.mem x H ∧ ∃ r, M.mem r B ∧ M.MemberSubset r x) ∧ (M.mem B U ↔ M.mem C V)

/-- 全体合法非空词的测度取值仍来自同一份固定复制。
    每行既有连续统后继完备性，也有由原根切片送入地面的指定完备界。 -/
theorem Td_seed_table_d.measure_pool_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D A' F θ e P τ χ η γ S A₀ J Y Y₀ a κ : M.Domain}
    {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A₀ J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y Y₀)
    (dsc : Td_bad_descents_d Z ω L' D A' F θ μ) (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L')
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual I X ω)
    (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P) (succ : M.IsHartogsNumber I χ τ)
    (closed₀ : Ec_closed_d τ W) (γη : M.mem γ η)
    (rank : V_d I η W) (lim : M.IsLimitOrdinal η) (wη : M.mem ω η)
    (bound : Td_root_bound_d Z ω o L' F γ X A π z W α μ)
    (aD : M.mem a (μ.g 6)) (aγ : Rd_entry_d a (μ.g 5) (μ.g 4)) (aκ : Rd_entry_d a κ π)
    (oκ : M.IsOrdinal κ) :
    ∃ G U₀ Uₚ, Td_measure_pool_d Z ω χ o L' μ.Y J Y γ S G U₀ Uₚ ∧
      Td_measure_pool_d Z ω κ o L' μ.Y J Y γ S G U₀ Uₚ := by
  let kp := ZF.modelsKP Z
  have mark : Td_mark_tree_d Z ω μ.F μ.L μ.Y μ.B μ.T := p.time ▸ p.tree
  obtain_dep ⟨_,_,_,_,_,_,tab⟩ := work.pool
  have build s (sS : M.mem s S) :
      ∃ U l D₀ P₁ K R, Td_measure_row_d Z o L' μ.Y J Y s U ∧
        (∀ U', Td_measure_row_d Z o L' μ.Y J Y s U' → U = U') ∧
        Fn0_d l μ.Y s ∧ M.IsFunctionSpace I D₀ l Y ∧ FilterZF.Maximal_d (ℳ := M) D₀ U ∧
        Ed_complete_d χ D₀ U ∧ Ed_complete_d κ D₀ U ∧ Td_seed_section_d Z μ.Y J s l Y P₁ K γ R ∧ M.mem R U := by
    obtain_dep ⟨sT,m,l,ml,fs⟩ := (seeds.domain s).mp sS
    let sf := fn0_function_l kp fs
    obtain_dep ⟨w,_,sw⟩ := seeds.function.2.2 s sS
    obtain_dep ⟨U,H,Q',G',tree,hist,root,raw,cut⟩ := p.word_run_l Z CM work empty hw sf ml ((mark.nodes s).mp sT).2
    obtain_dep ⟨n,k,v,q,j,X₁,A₁,π₁,z₁,W₁,α₁,g,Y₁,a,P₁,K,R,D₀,D₁,F₀,nk,ft,nv,vq,last,jz,hg,YY₁,aW,dW,rW,
      seq,sec,measure,complete⟩ :=
      seeds.marked_measure_l Z CM letters dsc bad p work empty code power card succ closed₀ γη rank lim wη bound
        tree hist root cut sf.1 (fun _ h => h) sw
    obtain_dep ⟨k',kw,fn⟩ := (mark.words s).mp (mark.tree.1 s sT)
    have kw' := (fn.2.1.eq Z.1 (fn0_function_l kp ft).2.1) ▸ kw
    have row := measure.row_l Z hw kw' cut sf.1 (fun _ h => h) nk ft nv vq hg seq
    obtain_dep ⟨_,_,oz,src⟩ := hist.row_l Z root
    obtain_dep ⟨_,_,R₀,_,_,_,_,_,mW,_,_,_,_,_,_⟩ := src
    obtain_dep ⟨_,_,_,dst⟩ := hist.row_l Z last
    obtain_dep ⟨_,_,R₁,_,_,_,_,_,m₁,_,s₁,_,_,_,_⟩ := dst
    have f := hist.diagram.elementary o j g z W R₀ z₁ W₁ R₁ hg oz jz mW.1 m₁.1
    have jw := (hist.diagram.model_domain j).mpr ⟨z₁,jz⟩
    have fixed := (hist.fixed_budget_l Z tree raw empty root aD aγ aκ j _ _ _ _ _ _ jw last).2 o g hg
    have high := measure.complete_l Z hw rank lim mW m₁ s₁.source.transitive f oκ (fun x hx => fixed x (.inl hx))
    exact_pack ⟨F₀,k,D₀,P₁,K,R,row,fun F₁ h => row.eq_l Z hw kw' tab.function.1
      hist.diagram cut (fun _ h => h) nk ft nv vq h,ft,measure.words,measure.ultra,complete,high,sec,measure.concentrated⟩
  let ξ : Env M 5 := ⟨fun i => [Y,J,μ.Y,L',o].get i,fun _ => o⟩
  let φ : BinarySchema 5 := { code := closedₛ (td_measure_row_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest) }
  have sat s U : φ.denote ξ s U ↔ Td_measure_row_d Z o L' μ.Y J Y s U := readₛ td_measure_row_sat_l Z ..
  obtain_dep ⟨B,G,fn,rows⟩ := ZFC.collect_choice_l I CM φ ξ S (fun s hs => by
    obtain_dep ⟨U,_,_,_,_,_,row,_⟩ := build s hs
    exact ⟨U,(sat s U).mpr row⟩)
  obtain ⟨Uₚ,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have fg : M.IsSetFunctionFromTo I G S Uₚ := ⟨fn.1,fn.2.1,fun s hs => by
    obtain_dep ⟨U,_,su⟩ := fn.2.2 s hs
    exact ⟨U,(range U).mpr ⟨s,su⟩,su⟩⟩
  obtain_dep ⟨b,bf⟩ := ZF.countable_fseq_l I Z hw (p.countable small) mark.words
  obtain_dep ⟨a,af⟩ := ZF.exists_inclusionInjection Z I (fun s hs => mark.tree.1 s ((seeds.domain s).mp hs).1)
  obtain ⟨f,ff⟩ := ZFC.surjection_bound_l I CM fg (fun U hU => by
    obtain_dep ⟨s,su⟩ := (range U).mp hU
    exact ⟨s,fg.input_mem_of_pairMember su,su⟩)
  obtain_dep ⟨e',ef⟩ := ZF.exists_compositionInjection Z I ff af
  have read s U (su : Rd_entry_d s U G) := (sat s U).mp (rows s U su)
  obtain_dep ⟨Dₑ,Uₑ,spaceₑ,ultraₑ,completeₑ⟩ := td_zero_measure_l (A := Y) Z empty
  obtain ⟨Pₑ,ins⟩ := KP.exists_insert kp Uₚ Uₑ
  have fP := fg.mono_target_l I (fun x hx => (ins x).mpr (.inl hx))
  have countP := ZF.countable_insert_l I Z hw (ZF.exists_compositionInjection Z I ef bf) ins
  have base : Td_measure_pool_d Z ω χ o L' μ.Y J Y γ S G Uₑ Pₑ := by
    refine_pack ⟨fP,fun U => (ins U).trans (or_congr (range U) Iff.rfl),⟨Dₑ,spaceₑ,ultraₑ,completeₑ⟩,countP,read,?_,?_⟩
    · intro s U su
      obtain_dep ⟨U₀,l,D₀,P₁,K,R,_,eq,fs,sp,ultra,complete,_,sec,rU⟩ := build s (fg.input_mem_of_pairMember su)
      obtain rfl := eq U (read s U su)
      exact_pack ⟨l,D₀,P₁,K,R,fs,sp,ultra,complete,sec,rU⟩
    intro s t U V su tv st l k D₀ D₁ fs ft sp₀ sp₁ B bD
    have sS := fg.input_mem_of_pairMember su
    have tS := fg.input_mem_of_pairMember tv
    obtain_dep ⟨tT,m,k₀,mk,ft₀⟩ := (seeds.domain t).mp tS
    have tf := fn0_function_l kp ft₀
    obtain_dep ⟨w,_,sw⟩ := seeds.function.2.2 s sS
    obtain_dep ⟨v,_,tw⟩ := seeds.function.2.2 t tS
    obtain_dep ⟨C,H,Q',G',tree,hist,root,_,cut⟩ := p.word_run_l Z CM work empty hw tf mk ((mark.nodes t).mp tT).2
    have tt : M.MemberSubset t t := fun _ h => h
    obtain_dep ⟨n,l',v₀,p₀,i,X₀,A₀',π₀,z₀,W₀,α₀,g₀,Y₀',a₀,_,_,R₀,H₀,H₀',U₀,nl,fs',nv₀,pi,first,iz,hg₀,
      YY₀,aW₀,dW₀,_,seq₀,_,meas₀,_⟩ :=
      seeds.marked_measure_l Z CM letters dsc bad p work empty code power card succ closed₀ γη rank lim wη bound
        tree hist root cut tf.1 st sw
    obtain_dep ⟨m,k',v₁,p₁,j,X₁,A₁,π₁,z₁,W₁,α₁,g₁,Y₁,a₁,_,_,R₁,H₁,H₁',U₁,mk',ft',mv₁,pj,last,jz,hg₁,
      YY₁,_,dW₁,_,seq₁,_,meas₁,_⟩ :=
      seeds.marked_measure_l Z CM letters dsc bad p work empty code power card succ closed₀ γη rank lim wη bound
        tree hist root cut tf.1 tt tw
    have le := (fn0_function_l kp fs).2.1.eq Z.1 (fn0_function_l kp fs').2.1
    have ke := (fn0_function_l kp ft).2.1.eq Z.1 (fn0_function_l kp ft').2.1
    subst l'
    subst k'
    have de := Z.1.eq_of_same_members D₀ H₀ fun x => (sp₀ x).trans (meas₀.words x).symm
    have he := Z.1.eq_of_same_members D₁ H₁ fun x => (sp₁ x).trans (meas₁.words x).symm
    subst D₀
    subst D₁
    obtain_dep ⟨l₀,lw₀,sf₀⟩ := (mark.words s).mp (mark.tree.1 s ((seeds.domain s).mp sS).1)
    obtain_dep ⟨k₁,kw₁,tf₁⟩ := (mark.words t).mp (mark.tree.1 t tT)
    have lw := (sf₀.2.1.eq Z.1 (fn0_function_l kp fs).2.1) ▸ lw₀
    have kw := (tf₁.2.1.eq Z.1 (fn0_function_l kp ft).2.1) ▸ kw₁
    have d := hist.diagram
    have row₀ := meas₀.row_l Z hw lw cut tf.1 st nl fs nv₀ pi hg₀ seq₀
    have row₁ := meas₁.row_l Z hw kw cut tf.1 tt mk' ft mv₁ pj hg₁ seq₁
    have e₀ := row₀.eq_l Z hw lw tab.function.1 d cut st nl fs nv₀ pi (read s U su)
    have e₁ := row₁.eq_l Z hw kw tab.function.1 d cut tt mk' ft mv₁ pj (read t V tv)
    subst U₀
    subst U₁
    obtain_dep ⟨_,_,oz,row⟩ := hist.row_l Z root
    obtain_dep ⟨_,_,r,_,_,_,_,_,mW,_,_,_,_,_,_⟩ := row
    obtain_dep ⟨_,_,_,row₀⟩ := hist.row_l Z first
    obtain_dep ⟨_,_,r₀,_,_,_,_,_,m₀,_,b₀,_,_,_,_⟩ := row₀
    obtain_dep ⟨_,_,_,row₁⟩ := hist.row_l Z last
    obtain_dep ⟨_,_,r₁,_,_,_,_,_,m₁,_,b₁,_,_,_,_⟩ := row₁
    have f₀ := d.elementary o i g₀ z W r z₀ W₀ r₀ hg₀ oz iz mW.1 m₀.1
    have f₁ := d.elementary o j g₁ z W r z₁ W₁ r₁ hg₁ oz jz mW.1 m₁.1
    have tr₀ := b₀.source.transitive
    have tr₁ := b₁.source.transitive
    obtain_dep ⟨g,a,hg,aa,rest⟩ := seq₀.prefix_l Z hw tab.function.1 seeds.function d cut cut tf.1 tf.1
      fs ft st tt st nl mk' nv₀ mv₁ pi pj iz jz m₀ m₁ tr₀ tr₁ b₀.source.omega_mem lw
      (f₀.1.1.output_mem_of_pairMember YY₀) aW₀ seq₁
    have edge := d.elementary i j g z₀ W₀ r₀ z₁ W₁ r₁ hg iz jz m₀.1 m₁.1
    exact meas₀.project_l Z hw rank tr₁ mW m₁ f₁ edge (d.comp o i j g₀ g g₁ hg₀ hg hg₁)
      meas₁ YY₁ YY₀ b₀.source.omega_mem lw tr₀ m₀ aa rest dW₀ dW₁ bD f₀
  refine ⟨G,Uₑ,Pₑ,base,⟨base.function,base.members,base.zero,base.countable,base.row,?_,base.project⟩⟩
  intro s U su
  obtain_dep ⟨U₀,l,D₀,P₁,K,R,_,eq,fs,sp,ultra,_,complete,sec,rU⟩ := build s (fg.input_mem_of_pairMember su)
  obtain rfl := eq U (read s U su)
  exact_pack ⟨l,D₀,P₁,K,R,fs,sp,ultra,complete,sec,rU⟩

end YesMetaZFC.SetTheory.LargeCardinal
