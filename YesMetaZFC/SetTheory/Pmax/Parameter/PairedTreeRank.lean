import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import YesMetaZFC.Model.SetTheory.DependentChoice

section _merged_0_PairedTree
/-! # 同一实数坐标上的正负树 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 两个实际前缀长度相同，每个位置的两个字母具有同一个自然数坐标。 -/
set_predicate Ka_match_d / ka_match_m (ω P Q n s t) in M :=
  ⟪Fn0_d(n,P,s) ∧ Fn0_d(n,Q,t) ∧ ∀ i ∈ n,
    ∃ p ∈ P, ∃ q ∈ Q, ∃ a ∈ ω, ∃ u ∈ p, ∃ b ∈ u, ∃ v ∈ q, ∃ c ∈ v,
      rd_entry0_sat_l(i,p,s) ∧ rd_entry0_sat_l(i,q,t) ∧ kpair0_sat_l(p,a,b) ∧ kpair0_sat_l(q,a,c)⟫

theorem ka_match_delta_l {n} (ω P Q k s t : Term n) : (ka_match_m ω P Q k s t).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ ?_))
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))))
  exact .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)))

set_predicate Ka_node_d / ka_node_m (ω P Q T U r) in M :=
  ⟪∃ s ∈ T, ∃ t ∈ U, ∃ n ∈ ω, kpair0_sat_l(r,s,t) ∧ Ka_match_d(ω,P,Q,n,s,t)⟫

set_predicate Ka_prefix_d / ka_prefix_m (T U r r') in M :=
  ⟪∃ s ∈ T, ∃ t ∈ U, ∃ v ∈ T, ∃ w ∈ U,
    kpair0_sat_l(r,s,t) ∧ kpair0_sat_l(r',v,w) ∧ s ⊆ v ∧ t ⊆ w⟫

set_predicate Ka_step_d / ka_step_m (ω P Q T U r r') in M :=
  ⟪∃ s ∈ T, ∃ t ∈ U, ∃ v ∈ T, ∃ w ∈ U,
    kpair0_sat_l(r,s,t) ∧ kpair0_sat_l(r',v,w) ∧ Tb_step_d(ω,P,s,v) ∧ Tb_step_d(ω,Q,t,w)⟫

theorem ka_step_delta_l {n} (ω P Q T U r r' : Term n) : (ka_step_m ω P Q T U r r').IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (tb_step_delta_l ..) (tb_step_delta_l ..)))))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

theorem Ka_match_d.prefix_l {ω P Q n m s t v w : M.Domain}
    (long : Ka_match_d ω P Q m v w) (vs : M.IsRestrictionOf I s v n) (wt : M.IsRestrictionOf I t w n)
    (nm : M.MemberSubset n m) : Ka_match_d ω P Q n s t := by
  have fv := fn0_function_l kp long.1
  have fw := fn0_function_l kp long.2.1
  refine ⟨fn0_of_function_l kp (vs.isSetFunctionFromTo fv nm),fn0_of_function_l kp (wt.isSetFunctionFromTo fw nm),?_⟩
  intro i hi
  obtain_dep ⟨a,ha,b,hb,d,hd,u,hu,g,hg,z,hz,k,hk,ia,ib,ag,bk⟩ := long.2.2 i (nm i hi)
  exact_pack ⟨a,ha,b,hb,d,hd,u,hu,g,hg,z,hz,k,hk,(vs.2 i a).mpr ⟨hi,ia⟩,(wt.2 i b).mpr ⟨hi,ib⟩,ag,bk⟩

/-- 任意两条给出同一实数的实际枝，其同长前缀满足同步条件。 -/
theorem ka_branch_prefix_l {ω P Q s t n f g x : M.Domain}
    (fs : M.IsSetFunctionFromTo I s n P) (ft : M.IsSetFunctionFromTo I t n Q)
    (sf : M.MemberSubset s f) (tg : M.MemberSubset t g)
    (ff : M.IsSetFunctionFromTo I f ω P) (fg : M.IsSetFunctionFromTo I g ω Q)
    (xf : M.IsLeftFunctionProjection I x f ω ω) (xg : M.IsLeftFunctionProjection I x g ω ω) :
    Ka_match_d ω P Q n s t := by
  refine ⟨fn0_of_function_l kp fs,fn0_of_function_l kp ft,?_⟩
  intro i hi
  obtain_dep ⟨p,hp,ip⟩ := fs.2.2 i hi
  obtain_dep ⟨q,hq,iq⟩ := ft.2.2 i hi
  have add {h v a b} (sub : M.MemberSubset h v) : Rd_entry_d a b h → Rd_entry_d a b v :=
    fun ⟨r,c,hr⟩ => ⟨r,c,sub r hr⟩
  obtain_dep ⟨a,ha,ia⟩ := xf.1.2.2 i (ff.input_mem_of_pairMember (add sf ip))
  obtain_dep ⟨p',b,ip',pb⟩ := (xf.2 i a).mp ia
  obtain_dep ⟨q',c,iq',qc⟩ := (xg.2 i a).mp ia
  have ep := ff.1.2 i p' p ip' (add sf ip)
  have eq := fg.1.2 i q' q iq' (add tg iq)
  have pb : KPair_d M p a b := ep ▸ pb
  have qc : KPair_d M q a c := eq ▸ qc
  obtain_dep ⟨u,hu,hb⟩ := (kpair_union_l M pb b).mpr (.inr rfl)
  obtain_dep ⟨v,hv,hc⟩ := (kpair_union_l M qc c).mpr (.inr rfl)
  exact_pack ⟨p,hp,q,hq,a,ha,u,hu,b,hb,v,hv,c,hc,ip,iq,pb,qc⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PairedTree

section _merged_1_PairedTreeRank
/-! # 同步树无枝时的实际排斥秩 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

private theorem ka_prefix_extension_l {ω P Q F G T U p r r' : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω P F) (space' : Fseq_space_d I ω Q G)
    (tree : Tree_d F T) (tree' : Tree_d G U)
    (node : Ka_node_d ω P Q T U p) (pre : Ka_prefix_d T U p r)
    (edge : Ka_step_d ω P Q T U r r') (last : Ka_node_d ω P Q T U r') :
    ∃ q, Ka_node_d ω P Q T U q ∧ Ka_step_d ω P Q T U p q ∧ Ka_prefix_d T U q r' := by
  obtain_dep ⟨s,hs,t,ht,n,nω,pt,sync⟩ := node
  obtain_dep ⟨s₀,_,t₀,_,s₁,_,t₁,_,pt₀,rt,ss,tt⟩ := pre
  obtain_dep ⟨s₂,_,t₂,_,s₃,hs₃,t₃,ht₃,rt₀,r't,step,step'⟩ := edge
  obtain_dep ⟨v,_,w,_,m,mω,r't₀,last⟩ := last
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pt pt₀
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M rt rt₀
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M r't r't₀
  obtain_dep ⟨l,lω,m₀,_,fl,fm,suc,sv⟩ := step
  obtain_dep ⟨_,_,_,_,_,_,_,tw⟩ := step'
  have em := (fn0_function_l kp fm).2.1.eq Z.1 (fn0_function_l kp last.1).2.1
  subst m₀
  have sf := fn0_function_l kp sync.1
  have nl : M.MemberSubset n l := fun i hi => by
    obtain_dep ⟨a,_,r,h,rS⟩ := sf.2.2 i hi
    exact (fl.bound_l ⟨r,h,ss r rS⟩).1
  obtain_dep ⟨j,sj,jω⟩ := hw.1.2 n nω
  have jm : M.MemberSubset j m := fun i hi => ((sj i).mp hi).elim
    (fun il => (suc i).mpr (.inl (nl i il)))
    (fun e => by
      have nm : M.mem n m := by
        rcases (hw.isOrdinal kp).wellOrder.linear.compare n nω l lω with eq | lt | gt
        · exact (Z.1.eq_of_same_members n l eq).symm ▸ suc.predecessor_mem
        · exact (suc n).mpr (.inl lt)
        · exact (KP.mem_irrefl_d kp l (nl l gt)).elim
      exact (Z.1.eq_of_same_members i n e).symm ▸ nm)
  obtain_dep ⟨s',rs⟩ := ZF.exists_restriction Z I s₃ j
  obtain_dep ⟨t',rt⟩ := ZF.exists_restriction Z I t₃ j
  have next := last.prefix_l Z rs rt jm
  have fs' := fn0_function_l kp next.1
  have ft' := fn0_function_l kp next.2.1
  have ssub := (ds_restrict_iff_l I fs' (fn0_function_l kp last.1).1).mp rs
  have tsub := (ds_restrict_iff_l I ft' (fn0_function_l kp last.2.1).1).mp rt
  have st := tree.2 s₃ hs₃ s' ((space s').mpr ⟨j,jω,fs'⟩) ssub
  have tu := tree'.2 t₃ ht₃ t' ((space' t').mpr ⟨j,jω,ft'⟩) tsub
  have ord : M.MemberSubset n j := fun i hi => (sj i).mpr (.inl hi)
  have ss' := ds_prefix_mono_l I sf fs'.1
    ((ds_restrict_iff_l I sf (fn0_function_l kp last.1).1).mpr (fun x hx => sv x (ss x hx))) rs ord
  have tf := fn0_function_l kp sync.2.1
  have tt' := ds_prefix_mono_l I tf ft'.1
    ((ds_restrict_iff_l I tf (fn0_function_l kp last.2.1).1).mpr (fun x hx => tw x (tt x hx))) rt ord
  obtain_dep ⟨q,qs⟩ := (I).total s' t'
  exact ⟨q,⟨s',st,t',tu,j,jω,qs,next⟩,
    ⟨s,hs,t,ht,s',st,t',tu,pt,qs,⟨n,nω,j,jω,sync.1,next.1,sj,ss'⟩,
      ⟨n,nω,j,jω,sync.2.1,next.2.1,sj,tt'⟩⟩,
    ⟨s',st,t',tu,s₃,hs₃,t₃,ht₃,qs,r't,ssub,tsub⟩⟩

/-- 对同步关系的任意无末端子集取前缀闭包，再构造从空前缀出发的同一条实际路径。 -/
private theorem ka_paired_branch_l {ω P Q F G T U D A Γ : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (pair : M.IsCartesianProduct I P ω Γ)
    (space : Fseq_space_d I ω P F) (space' : Fseq_space_d I ω Q G) (tree : Tree_d F T) (tree' : Tree_d G U)
    (nodes : ∀ p, M.mem p D ↔ Ka_node_d ω P Q T U p) (sub : M.MemberSubset A D)
    (ne : ∃ p, M.mem p A) (next : ∀ p, M.mem p A → ∃ q, M.mem q A ∧ Ka_step_d ω P Q T U p q) :
    ∃ x, Tp_projection_d I ω ω P F T x ∧ Tp_projection_d I ω ω Q G U x := by
  let ρ : Env M 3 := ⟨fun i => [T,U,A].get i,fun _ => ω⟩
  let φ : UnarySchema 3 := {code := closedₛ Formula.existsMem (.bound 3) (ka_prefix_m (.bound 2) (.bound 3) (.bound 1) .newest)}
  have sat p : φ.denote ρ p ↔ ∃ q, M.mem q A ∧ Ka_prefix_d T U p q := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,ka_prefix_sat_l Z.1]
    rfl
  obtain_dep ⟨B,read⟩ := ZF.separation_exists_d Z φ ρ D
  have member p := (read p).trans (and_congr_right fun _ => sat p)
  have pruned p (hp : M.mem p B) : ∃ r, M.mem r B ∧ Ka_step_d ω P Q T U p r := by
    obtain_dep ⟨pd,q,qa,pq⟩ := (member p).mp hp
    obtain_dep ⟨q',q'a,e⟩ := next q qa
    obtain_dep ⟨r,rn,step,pre⟩ := ka_prefix_extension_l Z hw space space' tree tree' ((nodes p).mp pd) pq e
      ((nodes q').mp (sub q' q'a))
    exact ⟨r,(member r).mpr ⟨(nodes r).mpr rn,q',q'a,pre⟩,step⟩
  let η : Env M 5 := ⟨fun i => [ω,P,Q,T,U].get i,fun _ => ω⟩
  let ψ : BinarySchema 5 := {code := closedₛ ka_step_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest}
  have view p q : ψ.denote η p q ↔ Ka_step_d ω P Q T U p q := readₛ ka_step_sat_l Z.1 ..
  obtain_dep ⟨E,_,er⟩ := ZF.exists_setRelationOn_of_denote Z I ψ η B
  have edges p q := (er p q).trans (and_congr_right fun _ => and_congr_right fun _ => view p q)
  obtain_dep ⟨o,ho,oω⟩ := hw.1.1
  obtain_dep ⟨r,ra⟩ := ne
  obtain_dep ⟨s,st,t,tu,n,_,rpair,_⟩ := (nodes r).mp (sub r ra)
  have empty : M.MemberSubset o s ∧ M.MemberSubset o t := ⟨fun a ha => (ho a ha).elim,fun a ha => (ho a ha).elim⟩
  have oT := tree.2 s st o ((space o).mpr ⟨o,oω,ds_empty_fun_l I ho⟩) empty.1
  have oU := tree'.2 t tu o ((space' o).mpr ⟨o,oω,ds_empty_fun_l I ho⟩) empty.2
  obtain_dep ⟨p,pt⟩ := (I).total o o
  have root : M.mem p B := (member p).mpr ⟨(nodes p).mpr ⟨o,oT,o,oU,o,oω,pt,
    fn0_of_function_l kp (ds_empty_fun_l I ho),fn0_of_function_l kp (ds_empty_fun_l I ho),fun i hi => (ho i hi).elim⟩,
    r,ra,o,oT,o,oU,s,st,t,tu,pt,rpair,empty.1,empty.2⟩
  obtain_dep ⟨H,fh,zero,chain⟩ := dc B E p root (fun q hq => by
    obtain_dep ⟨q',hq',e⟩ := pruned q hq
    exact ⟨q',hq',(edges q q').mpr ⟨hq,hq',e⟩⟩)
  obtain_dep ⟨X,xprod⟩ := ZF.exists_cartesianProduct Z I T U
  have into b (hb : M.mem b B) : M.mem b X := by
    obtain_dep ⟨s,st,t,tu,_,_,pair,_⟩ := (nodes b).mp ((member b).mp hb).1
    exact (xprod b).mpr ⟨s,st,t,tu,pair⟩
  have hx := fn0_function_l kp ((fn0_of_function_l kp fh).retarget_l (fun i b ib => into b (fh.output_mem_of_pairMember ib)))
  obtain_dep ⟨d,ld⟩ := tp_left_l I Z xprod
  obtain_dep ⟨J,fJ,hJ⟩ := ZF.fseq_compose_l I Z ld.1 hx
  obtain_dep ⟨K,fK,hK⟩ := tp_right_l I Z xprod hx
  have views {b s t i} (ib : Rd_entry_d i b H) (bst : KPair_d M b s t) :
      Rd_entry_d i s J ∧ Rd_entry_d i t K :=
    ⟨(hJ.2 i s).mpr ⟨b,ib,(ld.2 b s).mpr ⟨hx.output_mem_of_pairMember ib,t,bst⟩⟩,
      (hK i t).mpr ⟨b,s,ib,bst⟩⟩
  have next_both {i j : M.Domain} (ij : M.SuccessorOf j i) (iw : M.mem i ω) (jw : M.mem j ω) :
      ∃ s t v w, Rd_entry_d i s J ∧ Rd_entry_d i t K ∧ Rd_entry_d j v J ∧ Rd_entry_d j w K ∧
        Step_d I ω s v ∧ Step_d I ω t w := by
    obtain_dep ⟨b,_,ib⟩ := fh.2.2 i iw
    obtain_dep ⟨c,_,jc⟩ := fh.2.2 j jw
    obtain_dep ⟨s,st,t,tu,v,vt,w,wu,bst,cvw,sv,tw⟩ := ((edges b c).mp (chain i j b c ij ib jc)).2.2
    exact_pack ⟨s,t,v,w,(views ib bst).1,(views ib bst).2,(views jc cvw).1,(views jc cvw).2,
      (tb_step_l Z hw space (tree.1 s st) (tree.1 v vt)).mp sv,
      (tb_step_l Z hw space' (tree'.1 t tu) (tree'.1 w wu)).mp tw⟩
  obtain_dep ⟨f,ff,pf⟩ := ds_path_run_l I Z hw (fun s st => (space s).mp (tree.1 s st)) fJ ho
    (fun z hz => (views (zero z hz) pt).1) (fun i j s v ij is jv => by
      obtain_dep ⟨s',t,v',w,is',_,jv',_,sv,_⟩ := next_both ij (fJ.input_mem_of_pairMember is) (fJ.input_mem_of_pairMember jv)
      exact fJ.1.2 i s' s is' is ▸ fJ.1.2 j v' v jv' jv ▸ sv)
  obtain_dep ⟨g,fg,pg⟩ := ds_path_run_l I Z hw (fun s su => (space' s).mp (tree'.1 s su)) fK ho
    (fun z hz => (views (zero z hz) pt).2) (fun i j t w ij it jw => by
      obtain_dep ⟨s,t',v,w',_,it',_,jw',_,tw⟩ := next_both ij (fK.input_mem_of_pairMember it) (fK.input_mem_of_pairMember jw)
      exact fK.1.2 i t' t it' it ▸ fK.1.2 j w' w jw' jw ▸ tw)
  have branch {X F T H f} (fh : M.IsSetFunctionFromTo I H ω T) (ff : M.IsSetFunctionFromTo I f ω X)
      (space : Fseq_space_d I ω X F)
      (pref : ∀ n s, Rd_entry_d n s H → M.IsSetFunctionFromTo I s n X ∧ M.MemberSubset s f) : Branch_d F T f :=
    (tree_branch_l I Z hw space ff).mpr fun n nw => by
      obtain_dep ⟨s,st,ns⟩ := fh.2.2 n nw
      exact ⟨s,st,(ds_restrict_iff_l I (pref n s ns).1 ff.1).mpr (pref n s ns).2⟩
  obtain_dep ⟨e,left⟩ := tp_left_l I Z pair
  obtain_dep ⟨x,_,fx⟩ := ZF.fseq_compose_l I Z left.1 ff
  have xf := (left.projection_l I Z ff).mp fx
  have both i (hi : M.mem i ω) : ∃ p q a b c, Rd_entry_d i p f ∧ Rd_entry_d i q g ∧
      KPair_d M p a b ∧ KPair_d M q a c := by
    obtain_dep ⟨j,sj,jω⟩ := hw.1.2 i hi
    obtain_dep ⟨b,hb,jb⟩ := fh.2.2 j jω
    obtain_dep ⟨s,_,t,_,n,_,code,sync⟩ := (nodes b).mp ((member b).mp hb).1
    obtain_dep ⟨js,jt⟩ := views jb code
    have eq := (fn0_function_l kp sync.1).2.1.eq Z.1 (pf j s js).1.2.1
    subst n
    obtain_dep ⟨p,_,q,_,a,_,u,_,b,_,v,_,c,_,ip,iq,pab,qac⟩ := sync.2.2 i sj.predecessor_mem
    obtain_dep ⟨r,rp,hr⟩ := ip
    obtain_dep ⟨w,wq,hw⟩ := iq
    exact_pack ⟨p,q,a,b,c,⟨r,rp,(pf j s js).2 r hr⟩,⟨w,wq,(pg j t jt).2 w hw⟩,pab,qac⟩
  refine ⟨x,⟨f,ff,branch fJ ff space pf,xf⟩,⟨g,fg,branch fK fg space' pg,xf.1,fun i a => ?_⟩⟩
  constructor
  · intro ia
    obtain_dep ⟨p,q,a',b,c,ip,iq,pb,qc⟩ := both i (xf.1.input_mem_of_pairMember ia)
    obtain_dep ⟨p',b',ip',pb'⟩ := (xf.2 i a).mp ia
    have e := ff.1.2 i p' p ip' ip
    exact ⟨q,c,iq,(kpair_injective_l M pb (e ▸ pb')).1 ▸ qc⟩
  · rintro ⟨q,c,iq,qc⟩
    obtain_dep ⟨p,q',a',b,c',ip,iq',pb,qc'⟩ := both i (fg.input_mem_of_pairMember iq)
    have e := fg.1.2 i q' q iq' iq
    exact (xf.2 i a).mpr ⟨p,b,ip,(kpair_injective_l M (e ▸ qc') qc).1 ▸ pb⟩

/-- 同步关系的结点和秩均为实际集合，秩的取值满到它的序数界。 -/
theorem ka_paired_rank_l {ω P Q F G T U Γ : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (pair : M.IsCartesianProduct I P ω Γ)
    (space : Fseq_space_d I ω P F) (space' : Fseq_space_d I ω Q G) (tree : Tree_d F T) (tree' : Tree_d G U)
    (no : ∀ x, Tp_projection_d I ω ω P F T x → ¬ Tp_projection_d I ω ω Q G U x) :
    ∃ D α H, (∀ p, M.mem p D ↔ Ka_node_d ω P Q T U p) ∧ M.IsOrdinal α ∧
      M.IsSetFunctionFromTo I H D α ∧ M.IsSetSurjectiveOnto I H D α ∧
      ∀ p q a b, Rd_entry_d p a H → Rd_entry_d q b H → Ka_step_d ω P Q T U p q → M.mem b a := by
  obtain_dep ⟨X,prod⟩ := ZF.exists_cartesianProduct Z I T U
  let ρ : Env M 5 := ⟨fun i => [ω,P,Q,T,U].get i,fun _ => ω⟩
  let φ : UnarySchema 5 := {code := closedₛ ka_node_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest}
  have sat p : φ.denote ρ p ↔ Ka_node_d ω P Q T U p := readₛ ka_node_sat_l Z.1 ..
  obtain_dep ⟨D,read⟩ := ZF.separation_exists_d Z φ ρ X
  have nodes p : M.mem p D ↔ Ka_node_d ω P Q T U p := (read p).trans ⟨fun h => (sat p).mp h.2,fun h =>
    ⟨(prod p).mpr (by obtain_dep ⟨s,st,t,tu,_,_,pq,_⟩ := h; exact ⟨s,st,t,tu,pq⟩),(sat p).mpr h⟩⟩
  let ψ : BinarySchema 5 := {code := closedₛ ka_step_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest (.bound 1)}
  have view q p : ψ.denote ρ q p ↔ Ka_step_d ω P Q T U p q := readₛ ka_step_sat_l Z.1 ..
  obtain_dep ⟨E,_,er⟩ := ZF.exists_setRelationOn_of_denote Z I ψ ρ D
  have edges q p := (er q p).trans (and_congr_right fun _ => and_congr_right fun _ => view q p)
  have good : Wf_rel_d D E := by
    intro A sub ne
    apply Classical.byContradiction
    intro bad
    have next p (pa : M.mem p A) : ∃ q, M.mem q A ∧ Ka_step_d ω P Q T U p q := by
      apply Classical.byContradiction
      intro stop
      exact bad ⟨p,pa,fun q qa qp => stop ⟨q,qa,((edges q p).mp qp).2.2⟩⟩
    obtain_dep ⟨x,pos,neg⟩ := ka_paired_branch_l Z hw dc pair space space' tree tree' nodes sub ne next
    exact no x pos neg
  obtain_dep ⟨α,H,oα,fn,onto,rank⟩ := wr_exists_l I Z good
  exact_pack ⟨D,α,H,nodes,oα,fn,onto,fun p q a b pa qb e =>
    ((rank.2.2 p a pa).2 b).mpr ⟨q,b,fn.input_mem_of_pairMember qb,
      (edges q p).mpr ⟨fn.input_mem_of_pairMember qb,fn.input_mem_of_pairMember pa,e⟩,qb,.inl rfl⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PairedTreeRank
