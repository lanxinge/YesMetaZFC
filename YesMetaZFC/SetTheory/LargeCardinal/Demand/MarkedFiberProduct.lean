import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
import YesMetaZFC.SetTheory.LargeCardinal.Demand.SynchronizedColumns

/-! # 正负同步检验与下降支撑的实际乘积树 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 读取同步字母的标记列，同一实际函数也适用于有限词。 -/
theorem Td_sync_tree_d.mark_map_l {ω H S F T : M.Domain} {μ : Td_mark_context_m M}
    {p : Td_sync_tables_m M} (sync : Td_sync_tree_d Z ω μ p H S F T) :
    ∃ m, M.IsSetFunctionFromTo I m S μ.Y ∧
      ∀ n w h, M.IsSetFunctionFromTo I w n S → Fseq_recode_d I m w h →
        ∀ i u, Rd_entry_d i u h ↔ ∃ a k, Td_sync_at_d w i a u k := by
  obtain_dep ⟨_,g,_,fg,read⟩ := cl_pair_maps_l Z sync.alphabet
  obtain_dep ⟨f,_,ff,_,slot⟩ := cl_pair_maps_l Z sync.aux
  obtain_dep ⟨m,fm,comp⟩ := ZF.exists_compositionFunction Z I fg ff
  have image {a u v b k} (aS : M.mem a S) (ab : KPair_d M a b v) (vu : KPair_d M v u k) :
      Rd_entry_d a u m := by
    have av := (read a b v aS ab).2
    have uv := (slot v u k (fg.output_mem_of_pairMember av) vu).1
    exact (comp a u).mpr ⟨aS,v,av,uv⟩
  refine ⟨m,fm,fun n w h fw wh i u => ⟨?_,?_⟩⟩
  · intro iu
    obtain_dep ⟨z,iz,zu⟩ := (wh.2 i u).mp iu
    have zs := fw.output_mem_of_pairMember iz
    obtain_dep ⟨a,_,v,vh,zv⟩ := (sync.alphabet z).mp zs
    obtain_dep ⟨y,_,k,_,uv⟩ := (sync.aux v).mp vh
    have e := fm.1.2 z y u (image zs zv uv) zu
    exact_pack ⟨a,k,z,v,iz,zv,e ▸ uv⟩
  · rintro ⟨a,k,z,v,iz,zv,vu⟩
    exact (wh.2 i u).mpr ⟨z,iz,image (fw.output_mem_of_pairMember iz) zv vu⟩

private set_predicate Td_product_node_d / td_product_node_m (ω P S Y T F m b) in M using I, Z.1 :=
  ⟪∃ n ∈ ω, ∃ w a s R, Fn0_d(n,P,b) ∧ Fn0_d(n,S,w) ∧ Fn0_d(n,Y,a) ∧
    td_zip_sat_l(w,a,b) ∧ w ∈ T ∧ fseq_recode_sat_l(m,w,s) ∧ rd_entry0_sat_l(s,R,F) ∧ a ∈ R⟫

structure Td_fiber_product_d (ω o L V Y H F₀ T G Gₘ U₀ P H' T' : M.Domain) : Prop where
  tree : Tree_d H' T'
  fiber : ∀ n b w a h R, M.mem n ω → Fn0_d n P b → Fn0_d n V w → Fn0_d n Y a → Td_zip_d w a b →
        M.mem w T → Fn0_d n L h →
        (∀ i u, Rd_entry_d i u h ↔ ∃ x k, Td_sync_at_d w i x u k) →
        Rd_entry_d h R G → (M.mem b T' ↔ M.mem a R)
  branch : ∀ w x h k, M.IsSetFunctionFromTo I w ω V → Td_sync_columns_d Z ω L w x h k →
        (Branch_d F₀ T w ∧ Td_thread_complete_d Z ω o L Y H h Gₘ U₀ ↔
          ∃ b a, Fn0_d ω P b ∧ Fn0_d ω Y a ∧ Td_zip_d w a b ∧ Branch_d H' T' b)

/-- 真实同步树上的每个有限标记选择同一份下降纤维。该乘积的完整分支
    恰好来自具有完备塔的同步分支。 -/
theorem Td_sync_tree_d.fiber_product_l
    {ω o D e F θ S₀ A J Y W H γ Gₘ U₀ C G P₀ V F₀ T B₀ P H' : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (sync : Td_sync_tree_d Z ω μ p P₀ V F₀ T)
    (tab : Td_fiber_table_d Z o μ.Y J Y H γ μ.T Gₘ U₀ C G)
    (seeds : Td_seed_table_d Z D e F θ S₀ A J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y H)
    (mark : Td_mark_tree_d Z ω μ.F μ.L μ.Y μ.B μ.T) (hw : M.IsOmega ω)
    (code : M.IsSetInjectionFromTo I e D B₀)
    (pair : M.IsCartesianProduct I P V Y) (space : Fseq_space_d I ω P H')
    (classify : ∀ h, M.IsSetFunctionFromTo I h ω μ.Y → Branch_d μ.B μ.T h →
      (Td_thread_complete_d Z ω o μ.Y Y H h Gₘ U₀ ↔ ¬ M.mem h D)) :
    ∃ T', Td_fiber_product_d Z ω o μ.Y V Y H F₀ T G Gₘ U₀ P H' T' := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨m,fm,slot⟩ := sync.mark_map_l Z
  let ρ : Env M 7 := ⟨fun i => [m,G,T,Y,V,P,ω].get i,fun _ => m⟩
  let φ : UnarySchema 7 := {code := closedₛ (td_product_node_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat b : φ.denote ρ b ↔ Td_product_node_d Z ω P V Y T G m b := readₛ td_product_node_sat_l Z .. 
  obtain_dep ⟨T',sep⟩ := ZF.separation_exists_d Z φ ρ H'
  have read b : M.mem b T' ↔ Td_product_node_d Z ω P V Y T G m b := by
    refine (sep b).trans ⟨fun h => (sat b).mp h.2,?_⟩
    intro h
    obtain_dep ⟨n,nw,w,a,s,R,fn,fw,fa,zip,wt,ms,sR,aR⟩ := h
    exact ⟨(space b).mpr ⟨n,nw,fn0_function_l kp fn⟩,
      (sat b).mpr ⟨n,nw,w,a,s,R,fn,fw,fa,zip,wt,ms,sR,aR⟩⟩
  have mark_hit {n w s} (nw : M.mem n ω) (fw : M.IsSetFunctionFromTo I w n V)
      (wt : M.mem w T) (ms : Fseq_recode_d I m w s) : M.mem s μ.T := by
    have fs := ms.function_l I Z fm fw
    have check := ((sync.nodes w).mp wt).2
    have hit := slot n w s fw ms
    refine (mark.nodes s).mpr ⟨(mark.words s).mpr ⟨n,nw,fs⟩,?_⟩
    constructor
    · intro i u iu
      obtain_dep ⟨a,k,at₀⟩ := (hit i u).mp iu
      exact (check.1 i a u k at₀).1
    · intro i j u v ij iu jv
      obtain_dep ⟨a,k,at₀⟩ := (hit i u).mp iu
      obtain_dep ⟨b,l,at₁⟩ := (hit j v).mp jv
      exact (check.2 i j a b u v k l ij at₀ at₁).1
  have mark_eq {n w s} (fw : M.IsSetFunctionFromTo I w n V) (fs : M.IsSetFunctionFromTo I s n μ.Y)
      (h : ∀ i u, Rd_entry_d i u s ↔ ∃ x k, Td_sync_at_d w i x u k) : Fseq_recode_d I m w s := by
    obtain_dep ⟨s',fg,ms⟩ := ZF.fseq_compose_l I Z fm fw
    have eq := fs.1.1.eq_of_pairMember_iff Z.1 fg.1.1 (fun i u => (h i u).trans (slot n w s' fw ms i u).symm)
    exact eq.symm ▸ ms
  have arity {n k b b'} (fb : M.IsSetFunctionFromTo I b n P) (fb' : M.IsSetFunctionFromTo I b' k P)
      (sub : M.MemberSubset b' b) : M.MemberSubset k n := by
    intro i ik
    obtain_dep ⟨u,_,iu⟩ := fb'.2.2 i ik
    exact fb.input_mem_of_pairMember (iu.elim fun r h => ⟨r,h.1,sub r h.2⟩)
  have base : Tree_d H' T' := by
    refine ⟨fun x hx => ((sep x).mp hx).1,?_⟩
    intro b bb b' bf le
    obtain_dep ⟨n,nw,w,a,s,R,fb,fw,fa,zip,wt,ms,sR,aR⟩ := (read b).mp bb
    obtain_dep ⟨k,kw,fb'⟩ := (space b').mp bf
    let wf := fn0_function_l kp fw
    let af := fn0_function_l kp fa
    have kn := arity (fn0_function_l kp fb) fb' le
    obtain_dep ⟨w',rw⟩ := ZF.exists_restriction Z I w k
    obtain_dep ⟨a',ra⟩ := ZF.exists_restriction Z I a k
    have fw' := rw.isSetFunctionFromTo wf kn
    have fa' := ra.isSetFunctionFromTo af kn
    have wsub := (ds_restrict_iff_l I fw' wf.1).mp rw
    have asub := (ds_restrict_iff_l I fa' af.1).mp ra
    have rb := (ds_restrict_iff_l I fb' (fn0_function_l kp fb).1).mpr le
    have wT := sync.tree.2 w wt w' ((sync.words w').mpr ⟨k,kw,fw'⟩) wsub
    obtain_dep ⟨s',sf',ms'⟩ := ZF.fseq_compose_l I Z fm fw'
    have ss' := ms'.mono_l I ms wsub
    obtain_dep ⟨R',_,sR'⟩ := tab.function.2.2 s' (mark_hit kw fw' wT ms')
    obtain_dep ⟨j,_,_,sj,small,_⟩ := tab.section_at s' R' sR'
    obtain_dep ⟨l,_,_,sl,large,_⟩ := tab.section_at s R sR
    have jk := (fn0_function_l kp sj).2.1.eq Z.1 sf'.2.1
    have ln := (fn0_function_l kp sl).2.1.eq Z.1 (ms.function_l I Z fm wf).2.1
    subst j
    subst l
    have ar := small.prefix_l Z sj sl ss' asub (fn0_of_function_l kp fa') large aR
    exact (read b').mpr ⟨k,kw,w',a',s',R',fn0_of_function_l kp fb',fn0_of_function_l kp fw',
      fn0_of_function_l kp fa',zip.restrict_l Z rw ra rb,wT,ms',sR',ar⟩
  have exact_node n b w a h R (nw : M.mem n ω) (fb : Fn0_d n P b) (fw : Fn0_d n V w)
      (fa : Fn0_d n Y a) (zip : Td_zip_d w a b) (wT : M.mem w T)
      (ms : Fseq_recode_d I m w h) (hR : Rd_entry_d h R G) : M.mem b T' ↔ M.mem a R := by
    refine ⟨?_,fun ar => (read b).mpr ⟨n,nw,w,a,h,R,fb,fw,fa,zip,wT,ms,hR,ar⟩⟩
    intro bb
    obtain_dep ⟨l,_,u,v,t,Q,fl,fu,fv,z,_,mt,tQ,vQ⟩ := (read b).mp bb
    have eq := (fn0_function_l kp fl).2.1.eq Z.1 (fn0_function_l kp fb).2.1
    subst l
    have ab := (Td_zip_d.subset_l Z fw fa fb zip z).mp (fun _ h => h)
    have ba := (Td_zip_d.subset_l Z fu fv fb z zip).mp (fun _ h => h)
    obtain rfl := Z.1.eq_of_same_members w u fun i => ⟨ab.1 i,ba.1 i⟩
    obtain rfl := Z.1.eq_of_same_members a v fun i => ⟨ab.2 i,ba.2 i⟩
    have eq := ms.unique_l I Z.1 mt
    subst t
    exact (tab.function.1.2 h Q R tQ hR) ▸ vQ
  refine ⟨T',base,?_,?_⟩
  · intro n b w a h R nw fb fw fa zip wT fh read₀ hR
    exact exact_node n b w a h R nw fb fw fa zip wT
      (mark_eq (fn0_function_l kp fw) (fn0_function_l kp fh) read₀) hR
  intro w x h k fw cols
  have mm := mark_eq fw cols.mark (fun i u => ⟨fun iu => by
    have iw := cols.mark.input_mem_of_pairMember iu
    obtain_dep ⟨x,_,ix⟩ := cols.real.2.2 i iw
    obtain_dep ⟨k,_,ik⟩ := cols.number.2.2 i iw
    exact ⟨x,k,(cols.rows i x u k).mpr ⟨ix,iu,ik⟩⟩,
    fun ⟨x,k,h⟩ => ((cols.rows i x u k).mp h).2.1⟩)
  constructor
  · rintro ⟨path,complete⟩
    have hm := cols.mark_branch_l Z mark hw ((sync.branch_iff_l Z hw fw).mp path)
    obtain_dep ⟨a,fa,thread⟩ := tab.thread_l Z hw mark.words cols.mark hm complete
    obtain_dep ⟨b,fb,zip⟩ := td_zip_exists_l Z pair (fn0_of_function_l kp fw) (fn0_of_function_l kp fa)
    let bf := fn0_function_l kp fb
    refine_pack ⟨b,a,fb,fn0_of_function_l kp fa,zip,(tree_branch_l I Z hw space bf).mpr ?_⟩
    intro n nw
    obtain_dep ⟨b',f₀,rb,_⟩ := ds_prefix_l I Z hw bf nw
    obtain_dep ⟨w',wT,rw⟩ := (tree_branch_l I Z hw sync.words fw).mp path n nw
    obtain_dep ⟨s,sT,rs⟩ := (tree_branch_l I Z hw mark.words cols.mark).mp hm n nw
    have sw := hw.transitive kp n nw
    have fw' := rw.isSetFunctionFromTo fw sw
    have fs := rs.isSetFunctionFromTo cols.mark sw
    have sh := (ds_restrict_iff_l I fs cols.mark.1).mp rs
    obtain_dep ⟨R,_,sR⟩ := tab.function.2.2 s sT
    obtain_dep ⟨a',aR,fa',asub⟩ := thread n nw s R (fn0_of_function_l kp fs) sh sR
    have ra := (ds_restrict_iff_l I (fn0_function_l kp fa') fa.1).mpr asub
    obtain_dep ⟨s',sf',ms⟩ := ZF.fseq_compose_l I Z fm fw'
    have s' := ms.mono_l I mm ((ds_restrict_iff_l I fw' fw.1).mp rw)
    have eq := ((ds_restrict_iff_l I sf' cols.mark.1).mpr s').eq Z.1 rs
    have bT := (exact_node n b' w' a' s R nw (fn0_of_function_l kp f₀) (fn0_of_function_l kp fw') fa'
      (zip.restrict_l Z rw ra rb) wT (eq ▸ ms) sR).mpr aR
    exact ⟨b',bT,rb⟩
  · rintro ⟨b,a,fb,fa,zip,branch⟩
    have components n (nw : M.mem n ω) : ∃ u v t Q,
        Fn0_d n V u ∧ Fn0_d n Y v ∧ M.mem u T ∧ M.MemberSubset u w ∧ M.MemberSubset v a ∧
        Fseq_recode_d I m u t ∧ Rd_entry_d t Q G ∧ M.mem v Q := by
      obtain_dep ⟨b',bT,rb⟩ := (tree_branch_l I Z hw space (fn0_function_l kp fb)).mp branch n nw
      obtain_dep ⟨l,lw,u,v,t,Q,fl,fu,fv,z,uT,mt,tQ,vQ⟩ := (read b').mp bT
      have len := (fn0_function_l kp fl).2.1.eq Z.1
        (rb.isSetFunctionFromTo (fn0_function_l kp fb) (hw.transitive kp n nw)).2.1
      subst l
      have bv := (ds_restrict_iff_l I (fn0_function_l kp fl) (fn0_function_l kp fb).1).mp rb
      obtain_dep ⟨uw,va⟩ := (Td_zip_d.subset_l Z fu fv fl z zip).mp bv
      exact_pack ⟨u,v,t,Q,fu,fv,uT,uw,va,mt,tQ,vQ⟩
    have path := (tree_branch_l I Z hw sync.words fw).mpr (fun n nw => by
      obtain_dep ⟨u,_,_,_,fu,_,uT,uw,_⟩ := components n nw
      exact ⟨u,uT,(ds_restrict_iff_l I (fn0_function_l kp fu) fw.1).mpr uw⟩)
    have hm := cols.mark_branch_l Z mark hw ((sync.branch_iff_l Z hw fw).mp path)
    refine ⟨path,(classify h cols.mark hm).mpr ?_⟩
    apply tab.not_bad_l Z seeds letters hw mark.words code cols.mark hm (fn0_function_l kp fa)
    intro n nw s R fs sh sR
    obtain_dep ⟨u,v,t,Q,fu,fv,_,uw,va,mt,tQ,vQ⟩ := components n nw
    have ht := mt.mono_l I mm uw
    have ft := mt.function_l I Z fm (fn0_function_l kp fu)
    have eq := ((ds_restrict_iff_l I ft cols.mark.1).mpr ht).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l kp fs) cols.mark.1).mpr sh)
    exact ⟨v,tab.function.1.2 s Q R (eq ▸ tQ) sR ▸ vQ,fv,va⟩

end YesMetaZFC.SetTheory.LargeCardinal
