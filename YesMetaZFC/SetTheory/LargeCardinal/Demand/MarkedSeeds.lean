import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedBadBranches
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded

/-! # 坏标记枝的实际有限纤维函数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Td_fiber_index_d / td_fiber_index_m (D e s r) in M using Z.1 :=
  ⟪∃ h ∈ D, s ⊆ h ∧ rd_entry0_sat_l(h,r,e)⟫

private set_predicate Td_fiber_value_d / td_fiber_value_m (D e F s n r x) in M using Z.1 :=
  ⟪∃ h a v p i, h ∈ D ∧ s ⊆ h ∧ rd_entry0_sat_l(h,r,e) ∧ rd_entry0_sat_l(h,a,F) ∧
    rd_entry0_sat_l(n,v,s) ∧ kpair0_sat_l(v,p,i) ∧ rd_entry0_sat_l(i,x,a)⟫

/-- 纤维定义域是延长该有限词的坏枝实码。函数值读取该词最后一个标记的阶段。 -/
set_predicate Td_seed_fiber_d / td_seed_fiber_m (D e F θ s n B f) in M using Z.1 :=
  ⟪(∀ r, r ∈ B ↔ td_fiber_index_sat_l(D,e,s,r)) ∧ Fn0_d(B,θ,f) ∧
    ∀ r x, rd_entry0_sat_l(r,x,f) ↔ td_fiber_value_sat_l(D,e,F,s,n,r,x)⟫

/-- 非空有限词的实际长度为其末下标的后继。 -/
private set_predicate Td_seed_word_d / td_seed_word_m (Y s) in M using Z.1 :=
  ⟪∃ n l, KP.succ0_sat_l(l,n) ∧ Fn0_d(l,Y,s)⟫

private set_predicate Td_seed_row_d / td_seed_row_m (Y D e F θ s w) in M using Z.1 :=
  ⟪∃ n l B f, KP.succ0_sat_l(l,n) ∧ Fn0_d(l,Y,s) ∧ kpair0_sat_l(w,B,f) ∧
    td_seed_fiber_sat_l(D,e,F,θ,s,n,B,f)⟫

structure Td_seed_table_d (D e F θ S A J : M.Domain) (μ : Td_mark_context_m M) : Prop where
  domain : ∀ s, M.mem s S ↔ M.mem s μ.T ∧
    ∃ n l, M.SuccessorOf l n ∧ Fn0_d l μ.Y s
  function : M.IsSetFunctionFromTo I J S A
  read : ∀ s w, Rd_entry_d s w J →
    ∃ n l B f, M.SuccessorOf l n ∧ Fn0_d l μ.Y s ∧ KPair_d M w B f ∧ Td_seed_fiber_d D e F θ s n B f

/-- 一次在所有非空合法词上生成真实种子函数表，空纤维也由精确分离给出。 -/
theorem Td_bad_descents_d.seed_table_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D A' F θ e P : M.Domain} {μ : Td_mark_context_m M}
    (d : Td_bad_descents_d Z ω L' D A' F θ μ) (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L')
    (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P) :
    ∃ S A₀ J, Td_seed_table_d Z D e F θ S A₀ J μ := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 1 := ⟨fun _ => μ.Y, fun _ => μ.Y⟩
  let φ : UnarySchema 1 := { code := closedₛ td_seed_word_m (.bound 1) .newest }
  obtain_dep ⟨S,sep⟩ := ZF.separation_exists_d Z φ ρ μ.T
  have domain s : M.mem s S ↔ M.mem s μ.T ∧
      ∃ n l, M.SuccessorOf l n ∧ Fn0_d l μ.Y s :=
    (sep s).trans (and_congr_right (fun _ => readₛ td_seed_word_sat_l Z ..))
  have fiber (s n l : M.Domain) (hf : Fn0_d l μ.Y s) (nl : M.SuccessorOf l n) :
      ∃ B f, Td_seed_fiber_d D e F θ s n B f := by
    let fs := fn0_function_l kp hf
    let ψ : UnarySchema 3 := { code := closedₛ td_fiber_index_m (.bound 3) (.bound 2) (.bound 1) .newest }
    let η : Env M 3 := ⟨fun i => [s,e,D].get i,fun _ => s⟩
    obtain_dep ⟨B,split⟩ := ZF.separation_exists_d Z ψ η P
    have idx r : M.mem r B ↔ Td_fiber_index_d D e s r := by
      have sat : ψ.denote η r ↔ Td_fiber_index_d D e s r := readₛ td_fiber_index_sat_l Z ..
      exact ((split r).trans (and_congr_right fun _ => sat)).trans
        ⟨And.right,fun h => h.elim fun k hk => ⟨code.1.output_mem_of_pairMember hk.2.2,h⟩⟩
    let χ : BinarySchema 5 := { code := closedₛ (td_fiber_value_m
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
    let ξ : Env M 5 := ⟨fun i => [n,s,F,e,D].get i,fun _ => s⟩
    have sat r x : χ.denote ξ r x ↔ Td_fiber_value_d D e F s n r x := readₛ td_fiber_value_sat_l Z ..
    have value {h a v q i : M.Domain} (hh : M.mem h D) (sh : M.MemberSubset s h)
        (ha : Rd_entry_d h a F) (nv : Rd_entry_d n v s) (vi : KPair_d M v q i) :
        M.IsSetFunction I a ∧ (∃ x, Rd_entry_d i x a) ∧ ∀ x, Rd_entry_d i x a → M.mem x θ := by
      obtain_dep ⟨fh,path⟩ := bad.path h hh
      have nu : Rd_entry_d n v h := nv.elim fun w hw => ⟨w,hw.1,sh w hw.2⟩
      have alphabet : M.IsCartesianProduct I μ.Y μ.F ω := p.time ▸ p.tree.alphabet
      obtain_dep ⟨q',_,i',iw,vi'⟩ := (alphabet v).mp (fh.output_mem_of_pairMember nu)
      have iw' := (kpair_injective_l M vi' vi).2 ▸ iw
      obtain_dep ⟨f,B',U,H,Q',G',tree,_,trace,hist,root,cut⟩ := p.marked_run_l Z CM work empty fh path
      have ib := (trace.closure i).mpr ⟨n,v,q,i,nu,vi,tree.diagram.order.refl i iw'⟩
      obtain_dep ⟨desc,bound⟩ := d.read ha fh path trace cut hist.diagram
      obtain_dep ⟨A,g⟩ := desc.1
      let fn := fn0_function_l kp g
      exact ⟨fn.1,(fn.2.2 i ib).imp fun x hx => hx.2,bound i⟩
    obtain_dep ⟨f,fn,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I χ ξ (source := B) (target := θ)
      (fun r hr => by
        obtain_dep ⟨h,hh,sh,hr'⟩ := (idx r).mp hr
        obtain_dep ⟨a,_,ha⟩ := d.function.2.2 h hh
        obtain_dep ⟨v,hv,nv⟩ := fs.2.2 n nl.predecessor_mem
        have alphabet : M.IsCartesianProduct I μ.Y μ.F ω := p.time ▸ p.tree.alphabet
        obtain_dep ⟨q,_,i,_,vi⟩ := (alphabet v).mp hv
        obtain_dep ⟨x,ix⟩ := (value hh sh ha nv vi).2.1
        exact ⟨x,(sat r x).mpr ⟨h,a,v,q,i,hh,sh,hr',ha,nv,vi,ix⟩⟩)
      (fun r _ x y hx hy => by
        obtain_dep ⟨h,a,v,q,i,hh,sh,hr,ha,nv,vi,ix⟩ := (sat r x).mp hx
        obtain_dep ⟨h',a',v',q',i',_,_,hr',ha',nv',vi',iy⟩ := (sat r y).mp hy
        obtain rfl := code.2 h h' r hr hr'
        obtain rfl := d.function.1.2 h a a' ha ha'
        obtain rfl := fs.1.2 n v v' nv nv'
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M vi vi'
        exact (value hh sh ha nv vi).1.2 i x y ix iy)
      (fun r x _ hx => by
        obtain_dep ⟨h,a,v,q,i,hh,sh,_,ha,nv,vi,ix⟩ := (sat r x).mp hx
        exact (value hh sh ha nv vi).2.2 x ix)
    refine ⟨B,f,idx,fn0_of_function_l kp fn,fun r x => (rows r x).trans ?_⟩
    refine ⟨fun h => (sat r x).mp h.2,fun h => ⟨?_,(sat r x).mpr h⟩⟩
    obtain_dep ⟨h,a,v,q,i,hh,sh,hr,_,_,_,_⟩ := h
    exact (idx r).mpr ⟨h,hh,sh,hr⟩
  let χ : BinarySchema 5 := { code := closedₛ (td_seed_row_m
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ξ : Env M 5 := ⟨fun i => [θ,F,e,D,μ.Y].get i,fun _ => θ⟩
  have sat s w : χ.denote ξ s w ↔ Td_seed_row_d μ.Y D e F θ s w := readₛ td_seed_row_sat_l Z Z ..
  obtain_dep ⟨A₀,J,fn,rows⟩ := ZFC.collect_choice_l I CM χ ξ S (by
    intro s hs
    obtain_dep ⟨_,n,l,nl,hf⟩ := (domain s).mp hs
    obtain_dep ⟨B,f,F⟩ := fiber s n l hf nl
    obtain_dep ⟨w,pair⟩ := (I).total B f
    exact ⟨w,(sat s w).mpr ⟨n,l,B,f,nl,hf,pair,F⟩⟩)
  exact_pack ⟨S,A₀,J,domain,fn,fun s w sw => (sat s w).mp (rows s w sw)⟩

private set_predicate Td_seed_support_d / td_seed_support_m (J γ x) in M using Z.1 :=
  ⟪∃ s w B f, rd_entry0_sat_l(s,w,J) ∧ kpair0_sat_l(w,B,f) ∧ Fn0_d(B,γ,x)⟫

structure Td_seed_alphabet_d (ω J γ W U H : M.Domain) : Prop where
  carrier : M.mem U W
  words_mem : M.mem H W
  words : Fseq_space_d I ω U H
  read : ∀ x, M.mem x U ↔ ∃ s w B f, Rd_entry_d s w J ∧ KPair_d M w B f ∧ Fn0_d B γ x
  fibers : ∀ s w B f, Rd_entry_d s w J → KPair_d M w B f →
    ∃ A₀, M.mem A₀ W ∧ M.IsFunctionSpace I A₀ B γ ∧ M.MemberSubset A₀ U

/-- 共用支撑是各真实有限纤维上的 γ 值函数之并。整个支撑、有限词域和
    各纤维的函数空间都已属于共同根秩层。 -/
theorem Td_seed_table_d.support_l
    {ω D e F θ S A J P η W γ : M.Domain} {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A J μ) (hw : M.IsOmega ω)
    (code : M.IsSetInjectionFromTo I e D P) (rank : V_d I η W)
    (lim : M.IsLimitOrdinal η) (wη : M.mem ω η) (power : M.IsPowerSetOf P ω) (γη : M.mem γ η) :
    ∃ U H, Td_seed_alphabet_d Z ω J γ W U H := by
  let kp := ZF.modelsKP Z
  have wW := ZF.v_ordinal_mem_l I Z rank wη
  have pW := v_power_mem_l I rank lim wW power
  have γW := ZF.v_ordinal_mem_l I Z rank γη
  obtain_dep ⟨K,pk⟩ := ZF.exists_cartesianProduct Z I P γ
  have kW := ZF.v_product_mem_l I Z rank lim pW γW pk
  obtain_dep ⟨V,pV⟩ := ZF.exists_powerSet Z K
  have vW := v_power_mem_l I rank lim kW pV
  let ρ : Env M 2 := ⟨Fin.cases γ (fun _ => J), fun _ => γ⟩
  let φ : UnarySchema 2 := {code := closedₛ td_seed_support_m (.bound 2) (.bound 1) .newest}
  have sat x : φ.denote ρ x ↔ Td_seed_support_d J γ x := readₛ td_seed_support_sat_l Z ..
  obtain_dep ⟨U,sep⟩ := ZF.separation_exists_d Z φ ρ V
  have read x : M.mem x U ↔ Td_seed_support_d J γ x := by
    refine ((sep x).trans (and_congr_right fun _ => sat x)).trans ⟨And.right,?_⟩
    intro hx
    obtain_dep ⟨s,w,B,f,sw,pair,fn⟩ := hx
    obtain_dep ⟨n,l,B',f',_,_,pair',fiber⟩ := seeds.read s w sw
    have eq := (kpair_injective_l M pair' pair).1
    have bp : M.MemberSubset B P := fun r hr => by
      obtain_dep ⟨k,_,_,kr⟩ := (fiber.1 r).mp (eq.symm ▸ hr)
      exact code.1.output_mem_of_pairMember kr
    refine_pack ⟨(pV x).mpr (fun q hq => ?_),s,w,B,f,sw,pair,fn⟩
    obtain_dep ⟨r,hr,y,hy,pr⟩ := fn.1 q hq
    exact (pk q).mpr ⟨r,bp r hr,y,hy,pr⟩
  have uW := v_subset_mem_l I rank vW (fun x hx => ((sep x).mp hx).1)
  obtain_dep ⟨H,space⟩ := ZF.fseq_space_exists_l I Z hw U
  have hW := ZF.v_fseq_mem_l I Z rank lim hw wW uW space
  refine ⟨U,H,⟨uW,hW,space,read,?_⟩⟩
  intro s w B f sw pair
  obtain ⟨A₀,space⟩ := ZF.exists_functionSpace Z I B γ
  have sub : M.MemberSubset A₀ U := fun x hx => (read x).mpr
    ⟨s,w,B,f,sw,pair,fn0_of_function_l kp ((space x).mp hx)⟩
  exact ⟨A₀,v_subset_mem_l I rank uW sub,space,sub⟩

/-- 任意无枝检验树的最小序数秩仍在同一个根秩层。
    先用实码域上的局部函数估出有限词域大小，再用实际秩函数的满射控制其序数域。 -/
theorem Td_seed_table_d.rank_tests_l (CM : M.Models ZFC)
    {ω D e F θ S A J P τ η W γ U H : M.Domain} {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A J μ) (letters : Td_seed_alphabet_d Z ω J γ W U H)
    (hw : M.IsOmega ω) (code : M.IsSetInjectionFromTo I e D P)
    (budget : Ic_rank_budget_d Z ω P τ η W) (γη : M.mem γ η) :
    ∀ T, Tree_d H T → (∀ f, M.IsSetFunctionFromTo I f ω U → ¬ Branch_d H T f) →
      ∃ α R, M.mem T W ∧ M.mem α W ∧ M.mem R W ∧ Cg_rank_d ω U T α R := by
  let kp := ZF.modelsKP Z
  have lim := budget.regular.isLimitOrdinal
  obtain_dep ⟨κ,Pκ,ν,kinf,τκ,powκ,inf,card,har⟩ := budget.cover
  obtain_dep ⟨a,aa⟩ := budget.cardinal.2.symm Z I
  obtain_dep ⟨b,bb⟩ := ZF.exists_inclusionInjection Z I (kinf.1.1.transitive.memberSubset τκ)
  have pκ := ZF.exists_compositionInjection Z I aa.1 bb
  have uν : M.CardinalLessOrEqual I U ν := it_partial_function_size_l Z hw γη lim kinf powκ card har pκ (by
    intro u hu
    obtain_dep ⟨s,w,B,f,sw,pair,fn⟩ := (letters.read u).mp hu
    obtain_dep ⟨_,_,B₀,f₀,_,_,pair₀,fiber⟩ := seeds.read s w sw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair₀
    exact ⟨B,fun x hx => ((fiber.1 x).mp hx).elim fun h hh => code.1.output_mem_of_pairMember hh.2.2,fn⟩)
  obtain_dep ⟨c,cc⟩ := ZF.fseq_bound_l I Z hw inf uν letters.words
  intro T tree no
  obtain_dep ⟨E,edges⟩ := tree_edges_l I Z ω T
  obtain_dep ⟨α,R,oα,fn,onto,rank⟩ := wr_exists_l I Z
    (tree_wf_dc_l I Z hw (ZFC.dc_l I CM hw) letters.words tree edges no)
  obtain_dep ⟨u,uu⟩ := ZFC.surjection_bound_l I CM fn onto
  obtain_dep ⟨t,tt⟩ := ZF.exists_inclusionInjection Z I tree.1
  obtain_dep ⟨v,vv⟩ := ZF.exists_compositionInjection Z I uu tt
  have αη := (har.2 α oα).mpr (ZF.exists_compositionInjection Z I vv cc)
  have αW := ZF.v_ordinal_mem_l I Z budget.rank αη
  have tW := v_subset_mem_l I budget.rank letters.words_mem tree.1
  obtain_dep ⟨B,bW,tB,aB⟩ := v_joint_bound_l I budget.rank tW αW
  have rW := v_relation_mem_l I budget.rank lim bW (F := R) (fun p hp => by
    obtain_dep ⟨s,x,sx⟩ := fn.1.1 p hp
    have entry : Rd_entry_d s x R := ⟨p,sx,hp⟩
    exact ⟨s,tB s (fn.input_mem_of_pairMember entry),x,aB x (fn.output_mem_of_pairMember entry),sx⟩)
  have dec s t a b (sa : Rd_entry_d s a R) (tb : Rd_entry_d t b R) (edge : Tb_step_d ω U s t) : M.mem b a := by
    have sT := fn.input_mem_of_pairMember sa
    have tT := fn.input_mem_of_pairMember tb
    exact ((rank.2.2 s a sa).2 b).mpr ⟨t,b,tT,(edges.2 s t).mpr
      ⟨sT,tT,(tb_step_l Z hw letters.words (tree.1 s sT) (tree.1 t tT)).mp edge⟩,tb,.inl rfl⟩
  have fn' := fn0_of_function_l kp fn
  exact_pack ⟨α,R,tW,αW,rW,oα,fn',dec,tb_rank_prefix_l Z hw letters.words tree oα fn' dec⟩

/-- 纤维空间属于根模型。把它的相对函数空间公式送到目标后，
    目标已有的真实函数属于共用字母表的像。 -/
theorem Td_seed_alphabet_d.image_mem_l
    {ω J γ W U H c d R V S g s w B f B' β U' x : M.Domain}
    (letters : Td_seed_alphabet_d Z ω J γ W U H)
    (hw : M.IsOmega ω) (tr : M.TransitiveSet W) (tv : M.TransitiveSet V)
    (source : Smem_d I c W R) (target : Smem_d I d V S) (map : Smap_d I ω c d W V g)
    (sw : Rd_entry_d s w J) (pair : KPair_d M w B f)
    (BB' : Rd_entry_d B B' g) (γβ : Rd_entry_d γ β g) (UU' : Rd_entry_d U U' g)
    (xV : M.mem x V) (fn : Fn0_d B' β x) : M.mem x U' := by
  obtain_dep ⟨A,aW,space,sub⟩ := letters.fibers s w B f sw pair
  obtain_dep ⟨A',_,aa⟩ := map.1.1.2.2 A aW
  let φ : Formula 1 4 := .iff (.mem .newest (.bound 1)) (fn0_m (.bound 3) (.bound 2) .newest)
  let ρ : Env M 3 := ⟨Fin.cases A (Fin.cases γ (fun _ => B)),fun _ => A⟩
  let η : Env M 3 := ⟨Fin.cases A' (Fin.cases β (fun _ => B')),fun _ => A'⟩
  have transport := map.forall_delta_l Z hw tr tv source target φ
    (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
    (.iff (.mem ..) (fn0_delta_l ..)) ρ η (Fin.cases aa (Fin.cases γβ (fun _ => BB')))
  simp only [schema_read, φ,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,fn0_sat_l Z.1] at transport
  have ff := (transport.mp (fun y _ => (space y).trans ⟨fn0_of_function_l (ZF.modelsKP Z),
    fn0_function_l (ZF.modelsKP Z)⟩) x xV).mpr fn
  exact ((map.subset_l Z hw tr tv source target aa UU').mp sub) x ff

/-- 同一有限词的下降函数确实属于末标记的工作模型。
    值域用共用根序数在该结点的像界定。 -/
theorem Td_seed_table_d.capture_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D F θ e P τ γ S A₀ J Y Y₀ s w h
      T Q G E Λ H Q' G' : M.Domain} {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A₀ J μ)
    (letters : Td_seed_alphabet_d Z ω J γ W Y Y₀)
    (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L')
    (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P)
    (closed₀ : Ec_closed_d τ W) (γW : M.mem γ W)
    (bound : Td_root_bound_d Z ω o L' F γ X A π z W α μ)
    (tree : It_tree_d Z ω c ω T Q G E) (hist : Ic_history_d Z ω T Q G E Λ ω H T Q' G')
    (root : Ic_at_d H o X A π z W α) (cut : Td_mark_work_d L' h H Q' G' T Q G E)
    (sh : M.MemberSubset s h) (sw : Rd_entry_d s w J) :
    ∃ n l B φ u a i X₁ A₁ π₁ z₁ W₁ α₁ g β,
      M.SuccessorOf l n ∧ Fn0_d l μ.Y s ∧ KPair_d M w B φ ∧ Td_seed_fiber_d D e F θ s n B φ ∧
      Rd_entry_d n u s ∧ KPair_d M u a i ∧ Ic_at_d H i X₁ A₁ π₁ z₁ W₁ α₁ ∧ Rd_entry_d i z₁ Q' ∧
      It_map_d G' o i g ∧ Rd_entry_d γ β g ∧ M.IsOrdinal β ∧
      M.mem β W₁ ∧ M.mem B W₁ ∧ M.mem φ W₁ ∧ Fn0_d B β φ ∧
      ∃ Y₁, Rd_entry_d Y Y₁ g ∧ M.mem φ Y₁ := by
  let kp := ZF.modelsKP Z
  have hw := tree.omega
  have lf := work.pool.elim fun _ ⟨_,_,_,_,_,table⟩ => table.function.1
  obtain_dep ⟨n,l,B,φ,nl,fs,wφ,fiber⟩ := seeds.read s w sw
  let fn := fn0_function_l kp fs
  obtain_dep ⟨u,uY,nu⟩ := fn.2.2 n nl.predecessor_mem
  have lift {x : M.Domain} (sx : M.MemberSubset s x) : Rd_entry_d n u x :=
    nu.elim fun v nv => ⟨v,nv.1,sx v nv.2⟩
  have alphabet : M.IsCartesianProduct I μ.Y μ.F ω := p.time ▸ p.tree.alphabet
  obtain_dep ⟨a,_,i,iw,ui⟩ := (alphabet u).mp uY
  obtain_dep ⟨_,X₁,A₁,π₁,z₁,W₁,α₁,first,_,iz,row⟩ := hist.at_l Z iw
  obtain_dep ⟨_,_,S₁,_,_,_,_,_,m₁,_,work₁,_,_,_,_⟩ := row
  obtain_dep ⟨_,_,oz,row₀⟩ := hist.row_l Z root
  obtain_dep ⟨_,_,R,_,_,_,_,_,mW,_,work₀,_,_,_,_⟩ := row₀
  obtain_dep ⟨g,hg⟩ := hist.diagram.map_l Z (hist.diagram.order.root_l Z empty i iw)
  have e₁ := hist.diagram.elementary o i g z W R z₁ W₁ S₁ hg oz iz mW.1 m₁.1
  obtain_dep ⟨β,βW,γβ⟩ := e₁.1.1.2.2 γ γW
  have tr := work₁.source.transitive
  have oβ := e₁.ordinal_l Z hw work₀.source.transitive tr mW m₁ γβ bound.ordinal
  have values {r x : M.Domain} (rx : Rd_entry_d r x φ) : M.mem x β := by
    obtain_dep ⟨k,b,v,q,j,kD,sk,_,kb,nv,vj,jx⟩ := (fiber.2.2 r x).mp rx
    obtain rfl := fn.1.2 n v u nv nu
    have ix : Rd_entry_d i x b := (kpair_injective_l M vj ui).2 ▸ jx
    obtain_dep ⟨fk,path⟩ := bad.path k kD
    obtain_dep ⟨f,B₀,U,H₀,Q₀,G₀,_,_,trace,other,base,otherCut⟩ := p.marked_run_l Z CM work empty fk path
    obtain_dep ⟨_,j,v,uj,jv,same,_⟩ := Td_mark_work_d.agree_l Z lf cut otherCut (lift sh) (lift sk)
    have iv := (kpair_injective_l M uj ui).2 ▸ jv
    obtain_dep ⟨g',b',hg',γb',_,xb'⟩ := bound.read kb ix fk path trace otherCut other base
    have gg := hist.diagram.map_unique_l Z ((same.maps o i g' iv).mpr hg') hg
    subst g'
    exact (e₁.1.1.1.2 γ b' β γb' γβ) ▸ xb'
  have closed := (hist.continuum_l Z CM tree empty root closed₀ power card
    i X₁ A₁ π₁ z₁ W₁ α₁ iw first).1
  have small : M.MemberSubset B P := fun r hr => by
    obtain_dep ⟨k,_,_,kr⟩ := (fiber.1 r).mp hr
    exact code.1.output_mem_of_pairMember kr
  obtain_dep ⟨b,bi⟩ := ZF.exists_inclusionInjection Z I small
  obtain_dep ⟨j,ji⟩ := card.2.symm Z I
  have size := ZF.exists_compositionInjection Z I bi ji.1
  have keys : M.MemberSubset B W₁ := fun r hr =>
    closed.real_l Z work₁.source m₁ power ⟨j,ji.1⟩
      ((power r).mp (small r hr))
  have φβ := fiber.2.1.retarget_l (fun r x rx => values rx)
  have bW := closed.small_set_l Z hw work₁.source.omega_mem tr m₁ work₁.source.theory size keys
  have fW := closed.small_graph_l Z CM hw work₁.source.omega_mem tr m₁ work₁.source.theory
    (work₁.source.algebra_l kp).pair size φβ keys (fun r x rx => tr β βW x (values rx))
  have reals r (hr : M.mem r B) := (power r).mp (small r hr)
  have tr₀ := work₀.source.transitive
  have keys₀ : M.MemberSubset B W := fun r hr => closed₀.real_l Z work₀.source mW power ⟨j,ji.1⟩ (reals r hr)
  have bW₀ := closed₀.small_set_l Z hw work₀.source.omega_mem tr₀ mW work₀.source.theory size keys₀
  have BB := ec_real_family_fixed_l Z work₀.source closed₀ mW m₁ tr e₁ power ⟨j,ji.1⟩ bW₀ reals
  obtain_dep ⟨Y₁,_,YY₁⟩ := e₁.1.1.2.2 Y letters.carrier
  have fY := letters.image_mem_l Z hw work₀.source.transitive tr mW m₁ e₁ sw wφ BB γβ YY₁ fW φβ
  exact_pack ⟨n,l,B,φ,u,a,i,X₁,A₁,π₁,z₁,W₁,α₁,g,β,nl,fs,wφ,fiber,nu,ui,first,iz,hg,γβ,oβ,βW,bW,fW,φβ,Y₁,YY₁,fY⟩

/-- 延长有限标记词缩小其坏枝纤维。沿同一复制边搬运早期函数后，
    后期函数在整个较小定义域上逐点严格下降。 -/
theorem Td_seed_fiber_d.transport_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D A' F θ e P τ h
      T Q G E H Q' G' s s' n m B B' φ φ' u v a b i j g
      c₀ c₁ U R U' R' κ K β : M.Domain} {μ : Td_mark_context_m M}
    (d : Td_bad_descents_d Z ω L' D A' F θ μ) (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L')
    (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P)
    (cut : Td_mark_work_d L' h H Q' G' T Q G E)
    (early : Td_seed_fiber_d D e F θ s n B φ) (late : Td_seed_fiber_d D e F θ s' m B' φ')
    (sub : M.MemberSubset s s') (incl : M.MemberSubset s' h)
    (nu : Rd_entry_d n u s) (mv : Rd_entry_d m v s') (ui : KPair_d M u a i) (vj : KPair_d M v b j)
    (ij : M.mem i j) (hg : It_map_d G' i j g)
    (mx : Smem_d I c₀ U R) (my : Smem_d I c₁ U' R') (hy : M.TransitiveSet U')
    (map : Smap_d I ω c₀ c₁ U U' g) (source : Ep_source_d I ω κ K U R) (closed : Ec_closed_d τ U)
    (power : M.IsPowerSetOf P ω) (size : M.CardinalLessOrEqual I P τ)
    (φU : M.mem φ U) (βU : M.mem β U) (fn : Fn0_d B β φ) :
    Rd_entry_d B B g ∧ M.MemberSubset B' B ∧
    ∃ f β', M.mem f U' ∧ M.mem β' U' ∧ Rd_entry_d φ f g ∧ Rd_entry_d β β' g ∧ Fn0_d B β' f ∧
      ∀ r x, Rd_entry_d r x φ' → ∃ y, Rd_entry_d r y f ∧ M.mem x y := by
  have lf := work.pool.elim fun _ ⟨_,_,_,_,_,table⟩ => table.function.1
  have push {s t i u : M.Domain} (st : M.MemberSubset s t) (iu : Rd_entry_d i u s) : Rd_entry_d i u t :=
    iu.elim fun v h => ⟨v,h.1,st v h.2⟩
  have hω := source.omega
  have hx := source.transitive
  have BU := sc_function_domain_mem_l Z hω hx mx source.theory φU fn
  have reals r (hr : M.mem r B) : M.MemberSubset r ω := by
    obtain_dep ⟨k,_,_,kr⟩ := (early.1 r).mp hr
    exact (power r).mp (code.1.output_mem_of_pairMember kr)
  have BB := ec_real_family_fixed_l Z source closed mx my hy map power size BU reals
  have small : M.MemberSubset B' B := fun r hr => by
    obtain_dep ⟨k,kD,sk,kr⟩ := (late.1 r).mp hr
    exact (early.1 r).mpr ⟨k,kD,fun x hx => sk x (sub x hx),kr⟩
  obtain_dep ⟨f,fU,φf⟩ := map.1.1.2.2 φ φU
  obtain_dep ⟨β',bU,bβ⟩ := map.1.1.2.2 β βU
  refine_pack ⟨BB,small,f,β',fU,bU,φf,bβ,(map.function_l Z hω hx hy mx my BB bβ φf).mp fn,?_⟩
  intro r x rx
  have rB := small r (late.2.1.bound_l rx).1
  obtain_dep ⟨y,_,ry⟩ := fn.2.1 r rB
  obtain_dep ⟨k,l,v₀,b₀,j₀,kD,sk,kr,kl,mv₀,vj₀,jx⟩ := (late.2.2 r x).mp rx
  obtain_dep ⟨k',l',u₀,a₀,i₀,_,rk,kr',kl',nu₀,ui₀,iy⟩ := (early.2.2 r y).mp ry
  obtain rfl := code.2 k k' r kr kr'
  obtain rfl := d.function.1.2 k l l' kl kl'
  obtain_dep ⟨fk,path⟩ := bad.path k kD
  have sk₀ : M.MemberSubset s k := fun x hx => sk x (sub x hx)
  have vu := fk.1.2 m v₀ v (push sk mv₀) (push sk mv)
  have uu := fk.1.2 n u₀ u (push sk₀ nu₀) (push sk₀ nu)
  have ij₀ := (kpair_injective_l M (vu ▸ vj₀) vj).2
  have ii₀ := (kpair_injective_l M (uu ▸ ui₀) ui).2
  have ix : Rd_entry_d i y l := ii₀ ▸ iy
  have jx' : Rd_entry_d j x l := ij₀ ▸ jx
  obtain_dep ⟨a₁,B₀,V₀,H₀,Q₀,G₀,_,_,trace,hist,root,other⟩ := p.marked_run_l Z CM work empty fk path
  obtain_dep ⟨_,j',w,vj',jv,same,_⟩ := Td_mark_work_d.agree_l Z lf cut other (push incl mv) (push sk mv)
  have jw : M.mem j (w 6) := (kpair_injective_l M vj' vj).2 ▸ jv
  have desc := (d.read kl fk path trace other hist.diagram).1
  obtain_dep ⟨y',yy',xy'⟩ := desc.2.2 i j g y x ij ((same.maps i j g jw).mp hg) ix jx'
  have rr := ec_subset_omega_fixed_l Z hω hx hy mx my map source.omega_mem (hx B BU r rB) (reals r rB)
  exact ⟨y',(map.entry_l Z hω hx hy mx my rr yy' φf).mp ry,xy'⟩

end YesMetaZFC.SetTheory.LargeCardinal
