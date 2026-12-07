import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionSyntax
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded
import YesMetaZFC.SetTheory.Pmax.Hull.InternalProjection
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSequence
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

section _merged_0_ProjectionSection
/-! # 固定实数的实际前缀截面 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 树的向下封闭只需逐个长度检查，无须把全部有限列的集合列为参数。 -/
set_predicate Mh_tree_d / mh_tree_m (ω Q T) in M :=
  ⟪∀ s ∈ T, ∃ n ∈ ω, Fn0_d(n,Q,s) ∧ ∀ m ∈ n, ∃ t ∈ T, Fn0_d(m,Q,t) ∧ t ⊆ s⟫

theorem mh_tree_delta_l {n} (ω Q T : Term n) : (mh_tree_m ω Q T).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (fn0_delta_l ..)
    (.forallMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.atom ..))))))

/-- 整棵树的一条枝由每个长度上的实际前缀认证。 -/
set_predicate Mh_path_d / mh_path_m (ω Q T q) in M :=
  ⟪Fn0_d(ω,Q,q) ∧ ∀ n ∈ ω, ∃ s ∈ T, Fn0_d(n,Q,s) ∧ s ⊆ q⟫

theorem mh_path_delta_l {n} (ω Q T q : Term n) : (mh_path_m ω Q T q).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.atom ..))))

set_predicate Mh_section_d / mh_section_m (ω Q T x C) in M :=
  ⟪C ⊆ T ∧ ∀ s ∈ T, s ∈ C ↔ ∃ n ∈ ω, Fn0_d(n,Q,s) ∧ Mh_match_d(n,ω,Q,x,s)⟫

theorem mh_section_delta_l {n} (ω Q T x C : Term n) : (mh_section_m ω Q T x C).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (.conj (fn0_delta_l ..) (mh_match_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

theorem mh_path_iff_l {ω Q T F q : M.Domain} (hw : M.IsOmega ω) (space : Fseq_space_d I ω Q F) :
    Mh_path_d ω Q T q ↔ M.IsSetFunctionFromTo I q ω Q ∧ Branch_d F T q := by
  constructor
  · rintro ⟨fn,pre⟩
    have fq := fn0_function_l kp fn
    refine ⟨fq,(tree_branch_l I Z hw space fq).mpr fun n hn => ?_⟩
    obtain_dep ⟨s,st,fs,sq⟩ := pre n hn
    exact ⟨s,st,(ds_restrict_iff_l I (fn0_function_l kp fs) fq.1).mpr sq⟩
  · rintro ⟨fq,br⟩
    refine ⟨fn0_of_function_l kp fq,fun n hn => ?_⟩
    obtain_dep ⟨s,st,cut⟩ := (tree_branch_l I Z hw space fq).mp br n hn
    have fs := cut.isSetFunctionFromTo fq (hw.transitive kp n hn)
    exact ⟨s,st,fn0_of_function_l kp fs,(ds_restrict_iff_l I fs fq.1).mp cut⟩

theorem mh_tree_iff_l {ω Q F T : M.Domain} (hw : M.IsOmega ω) (space : Fseq_space_d I ω Q F) :
    Mh_tree_d ω Q T ↔ Tree_d F T := by
  constructor
  · intro tr
    have inside s (hs : M.mem s T) : M.mem s F := by
      obtain_dep ⟨n,hn,fn,_⟩ := tr s hs
      exact (space s).mpr ⟨n,hn,fn0_function_l kp fn⟩
    refine ⟨inside,fun s hs t ht sub => ?_⟩
    obtain_dep ⟨n,hn,fs,short⟩ := tr s hs
    obtain_dep ⟨m,hm,ft⟩ := (space t).mp ht
    have fs' := fn0_function_l kp fs
    have mn : M.MemberSubset m n := fun i hi => by
      obtain_dep ⟨a,_,p,hp,pt⟩ := ft.2.2 i hi
      exact fs'.input_mem_of_pairMember ⟨p,hp,sub p pt⟩
    rcases (hw.isOrdinal kp).wellOrder.linear.compare m hm n hn with eq | lt | gt
    · have eq := Z.1.eq_of_same_members m n eq
      have cut := (ds_restrict_iff_l I (eq ▸ ft : M.IsSetFunctionFromTo I t n Q) fs'.1).mpr sub
      have own := (ds_restrict_iff_l I fs' fs'.1).mpr (fun _ h => h)
      exact (cut.eq Z.1 own).symm ▸ hs
    · obtain_dep ⟨p,hp,fp,ps⟩ := short m lt
      have a := (ds_restrict_iff_l I ft fs'.1).mpr sub
      have b := (ds_restrict_iff_l I (fn0_function_l kp fp) fs'.1).mpr ps
      exact (a.eq Z.1 b).symm ▸ hp
    · exact (KP.mem_irrefl_d kp n (mn n gt)).elim
  · intro tree s hs
    obtain_dep ⟨n,hn,fs⟩ := (space s).mp (tree.1 s hs)
    refine ⟨n,hn,fn0_of_function_l kp fs,fun m mn => ?_⟩
    obtain_dep ⟨t,cut⟩ := ZF.exists_restriction Z I s m
    have ft := cut.isSetFunctionFromTo fs ((hw.members_areOrdinals kp n hn).transitive.memberSubset mn)
    have sub := (ds_restrict_iff_l I ft fs.1).mp cut
    exact ⟨t,tree.2 s hs t ((space t).mpr ⟨m,hw.transitive kp n hn m mn,ft⟩) sub,fn0_of_function_l kp ft,sub⟩

include Z in
/-- 缩短函数图只保留已有坐标，读出的首坐标不变。 -/
private theorem mh_match_restrict_l {ω Q x n m s t : M.Domain}
    (ft : Fn0_d m Q t) (fs : Fn0_d n Q s) (sub : M.MemberSubset t s)
    (mch : Mh_match_d n ω Q x s) : Mh_match_d m ω Q x t := by
  intro i im a aw ia
  obtain_dep ⟨b,_,ib⟩ := ft.2.1 i im
  have is : Rd_entry_d i b s := ib.elim fun p hp => ⟨p,hp.1,sub p hp.2⟩
  obtain_dep ⟨p,pQ,ip,u,up,v,vu,pair⟩ := mch i (fs.bound_l is).1 a aw ia
  exact_pack ⟨p,pQ,(fn0_function_l kp fs).1.2 i b p is ip ▸ ib,u,up,v,vu,pair⟩

theorem mh_section_exists_l (ext : Extensional M) (sep : Sep_schema_d M)
    (ω Q T x : M.Domain) : ∃ C, Mh_section_d ω Q T x C := by
  let ρ : Env M 3 := ⟨fun i => [ω,Q,x].get i,fun _ => ω⟩
  let φ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (.conj (fn0_m .newest (.bound 3) (.bound 1))
      (mh_match_m .newest (.bound 2) (.bound 3) (.bound 4) (.bound 1))) }
  obtain_dep ⟨C,h⟩ := sep φ ρ T
  have read s : φ.denote ρ s ↔ ∃ n, M.mem n ω ∧ Fn0_d n Q s ∧ Mh_match_d n ω Q x s := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      fn0_sat_l ext,mh_match_sat_l ext]
    rfl
  exact ⟨C,fun s hs => ((h s).mp hs).1,fun s st => (h s).trans ((and_iff_right st).trans (read s))⟩

theorem Mh_section_d.tree_l {ω Q F T x C : M.Domain}
    (space : Fseq_space_d I ω Q F) (tree : Tree_d F T) (sec : Mh_section_d ω Q T x C) :
    Tree_d F C := by
  refine ⟨fun s hs => tree.1 s (sec.1 s hs),fun s hs t ht sub => ?_⟩
  have st := sec.1 s hs
  have tt := tree.2 s st t ht sub
  obtain_dep ⟨n,_,fs,hs⟩ := (sec.2 s st).mp hs
  obtain_dep ⟨m,hm,ft⟩ := (space t).mp ht
  have ft₀ := fn0_of_function_l kp ft
  exact (sec.2 t tt).mpr ⟨m,hm,ft₀,mh_match_restrict_l Z ft₀ fs sub hs⟩

/-- 截面树上的整枝正好是原树中首坐标为 x 的同一函数图。 -/
theorem Mh_section_d.branch_l {ω Q F T x C q : M.Domain} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω Q F) (sec : Mh_section_d ω Q T x C)
    (fq : M.IsSetFunctionFromTo I q ω Q) (fx : Fn0_d ω ω x) :
    Branch_d F C q ↔ Mh_branch_d ω Q T x q := by
  have fq₀ := fn0_of_function_l kp fq
  constructor
  · intro br
    have pre := (tree_branch_l I Z hw space fq).mp br
    refine ⟨fq₀,fx,?_ ,fun n hn => ?_⟩
    · intro i iw a aw ia
      obtain_dep ⟨n,is,hn⟩ := hw.1.2 i iw
      obtain_dep ⟨s,sC,r⟩ := pre n hn
      have fs := r.isSetFunctionFromTo fq (hw.transitive kp n hn)
      have sub := (ds_restrict_iff_l I fs fq.1).mp r
      obtain_dep ⟨m,_,f,mch⟩ := (sec.2 s (sec.1 s sC)).mp sC
      obtain_dep ⟨b,_,ib⟩ := fs.2.2 i is.predecessor_mem
      obtain_dep ⟨p,pQ,ip,u,up,v,vu,pair⟩ := mch i (f.bound_l ib).1 a aw ia
      exact_pack ⟨p,pQ,ip.elim (fun t h => ⟨t,h.1,sub t h.2⟩),u,up,v,vu,pair⟩
    · obtain_dep ⟨s,sC,r⟩ := pre n hn
      have fs := r.isSetFunctionFromTo fq (hw.transitive kp n hn)
      exact ⟨s,sec.1 s sC,fn0_of_function_l kp fs,(ds_restrict_iff_l I fs fq.1).mp r⟩
  · intro b s hs sub
    obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
    obtain_dep ⟨t,tT,ft,tq⟩ := b.2.2.2 n hn
    have r₁ := (ds_restrict_iff_l I fs fq.1).mpr sub
    have r₂ := (ds_restrict_iff_l I (fn0_function_l kp ft) fq.1).mpr tq
    have st : M.mem s T := (r₁.eq Z.1 r₂).symm ▸ tT
    have fs₀ := fn0_of_function_l kp fs
    exact (sec.2 s st).mpr ⟨n,hn,fs₀,mh_match_restrict_l Z fs₀ fq₀ sub b.2.2.1⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_ProjectionSection

section _merged_1_ProjectionRank
/-! # 整树与固定实数截面的实际分支回收 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

private noncomputable def mh_branch_rank_m : Formula 1 3 :=
  .imp (.conj (Formula.isOmega (.bound 0)) (mh_tree_m (.bound 0) (.bound 1) (.bound 2)))
    (.disj (.existsE (mh_path_m (.bound 1) (.bound 2) (.bound 3) .newest))
      (.existsE (.existsE (cg_rank0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest))))

private theorem mh_branch_rank_closed_l : mh_branch_rank_m.FreeClosed :=
  ⟨⟨Formula.isOmega_freeClosed _ rfl,mh_tree_m_freeClosed _ _ _ rfl rfl rfl⟩,
    mh_path_m_freeClosed _ _ _ _ rfl rfl rfl rfl,cg_rank0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩

noncomputable def mh_branch_rank_s : Sentence := Sentence.forallClosure mh_branch_rank_m mh_branch_rank_closed_l

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

include Z in
private theorem mh_branch_rank_relative_l {K : M.Domain} (tr : M.TransitiveSet K)
    (ne : Nonempty {a : M.Domain // M.mem a K}) (ρ : Env (rt_model_l K ne) 3) :
    let L := rt_model_l K ne
    let w := (ρ.bound 0).val
    let Q := (ρ.bound 1).val
    let T := (ρ.bound 2).val
    Formula.satisfies ρ mh_branch_rank_m ↔
      L.IsOmega (ρ.bound 0) ∧ Mh_tree_d w Q T →
        (∃ q : L.Domain, Mh_path_d w Q T q.val) ∨
          ∃ a R : L.Domain, Cg_rank_d w Q T a.val R.val := by
  let L := rt_model_l K ne
  let w := (ρ.bound 0).val
  let Q := (ρ.bound 1).val
  let T := (ρ.bound 2).val
  have tree : Formula.satisfies ρ (mh_tree_m (.bound 0) (.bound 1) (.bound 2)) ↔ Mh_tree_d w Q T :=
    (rt_model_delta_l tr ne (mh_tree_delta_l ..) ρ).trans (mh_tree_sat_l Z.1 ..)
  have br (q : L.Domain) : Formula.satisfies (ρ.push q)
      (mh_path_m (.bound 1) (.bound 2) (.bound 3) .newest) ↔ Mh_path_d w Q T q.val :=
    (rt_model_delta_l tr ne (mh_path_delta_l ..) (ρ.push q)).trans (mh_path_sat_l Z.1 ..)
  have rr (a R : L.Domain) : Formula.satisfies ((ρ.push a).push R)
      (cg_rank0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest) ↔ Cg_rank_d w Q T a.val R.val :=
    (rt_model_delta_l tr ne (cg_rank0_delta_l ..) ((ρ.push a).push R)).trans (cg_rank0_sat_l kp ..)
  change Formula.satisfies ρ mh_branch_rank_m ↔ _
  simp only [mh_branch_rank_m,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_disj_iff,Formula.satisfies_exists_iff,Formula.satisfies_isOmega_iff,tree,br,rr]
  rfl

/-- 规范下降秩满到其序数界，因此树有枝或有一份遗传大小受节点集控制的秩。 -/
theorem mh_branch_rank_valid_l (CM : M.Models ZFC) {ω θ K : M.Domain} (hw : M.IsOmega ω)
    (wθ : M.mem ω θ) (lim : M.IsLimitOrdinal θ) (card : M.IsCardinal I θ) (layer : H_d I θ K)
    (ne : Nonempty {x : M.Domain // M.mem x K}) :
    (rt_model_l K ne).SatisfiesSentence mh_branch_rank_s := by
  let L := rt_model_l K ne
  have tr := ZF.h_transitive_l I Z layer
  let w : L.Domain := ⟨ω,ZF.h_ordinal_l I Z lim layer wθ⟩
  have ow := rt_omega_l tr ne Z.1 w hw
  refine (Structure.satisfiesSentence_iff L _).mpr fun f =>
    (Formula.satisfies_forallClosure_iff f mh_branch_rank_m).mpr fun v => ?_
  let ρ : Env L 3 := ⟨v,f⟩
  refine (mh_branch_rank_relative_l Z tr ne ρ).mpr fun ⟨hω,tree⟩ => ?_
  have eq : (ρ.bound 0).val = ω := congrArg Subtype.val ((rt_model_ext_l Z.1 tr ne).eq_of_same_members
    (ρ.bound 0) w (fun x => ⟨hω.2 w ow.1 x,ow.2 (ρ.bound 0) hω.1 x⟩))
  let Q := ρ.bound 1
  let T := ρ.bound 2
  have tree₀ : Mh_tree_d ω Q.val T.val := eq ▸ tree
  have branch_or_rank : (∃ q : L.Domain, Mh_path_d ω Q.val T.val q.val) ∨
      ∃ a R : L.Domain, Cg_rank_d ω Q.val T.val a.val R.val := by
    classical
    obtain_dep ⟨F,space⟩ := ZF.fseq_space_exists_l I Z hw Q.val
    by_cases branch : ∃ q, M.IsSetFunctionFromTo I q ω Q.val ∧ Branch_d F T.val q
    · obtain_dep ⟨q,hq⟩ := branch
      have qK := kq_function_hmem_l Z hw lim wθ layer w.property Q.property hq.1
      exact .inl ⟨⟨q,qK⟩,(mh_path_iff_l Z hw space).mpr hq⟩
    · obtain_dep ⟨a,R,rank,onto⟩ := tree_rank_onto_l Z hw (ZFC.dc_l I CM hw) space
        ((mh_tree_iff_l Z hw space).mp tree₀) (fun q fq b => branch ⟨q,fq,b⟩)
      obtain_dep ⟨μ,μθ,dμ⟩ := ZF.hmem_size_l I Z ((layer T.val).mp T.property)
      have fn := fn0_function_l kp rank.function
      obtain_dep ⟨g,gg⟩ := ZF.ordinal_image_bound_l I Z (lim.1.mem μθ) dμ fn onto
      have aθ : M.mem a θ := by
        rcases rank.ordinal.trichotomy Z.1 lim.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp a θ) with e | h | h
        · exact (ZF.cardinal_not_le_member_l I Z card μθ ⟨g,Z.1.eq_of_same_members a θ e ▸ gg⟩).elim
        · exact h
        · obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection Z I (rank.ordinal.transitive.memberSubset h)
          exact (ZF.cardinal_not_le_member_l I Z card μθ (ZF.exists_compositionInjection Z I hj gg)).elim
      have aK := ZF.h_ordinal_l I Z lim layer aθ
      have rK := kq_function_hmem_l Z hw lim wθ layer T.property aK fn
      exact .inr ⟨⟨a,aK⟩,⟨R,rK⟩,rank⟩
  exact eq.symm ▸ branch_or_rank

/-- 母背景的整枝排除内部下降秩，因此工作模型能给出属于自己的某一条真实枝。 -/
theorem mh_branch_rank_capture_l {K c S ω Q F T : M.Domain}
    (src : Smem_d I c K S) (tr : M.TransitiveSet K) (hw : M.IsOmega ω)
    (sat : (smdl_structure_l I (R := S) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wK : M.mem ω K) (qK : M.mem Q K) (tK : M.mem T K)
    (space : Fseq_space_d I ω Q F) (tree : Tree_d F T)
    (has : ∃ q, M.IsSetFunctionFromTo I q ω Q ∧ Branch_d F T q) :
    ∃ q, M.mem q K ∧ M.IsSetFunctionFromTo I q ω Q ∧ Branch_d F T q := by
  let ne : Nonempty {a : M.Domain // M.mem a K} := ⟨⟨ω,wK⟩⟩
  let L := rt_model_l K ne
  let w : L.Domain := ⟨ω,wK⟩
  let ρ : Env L 3 := ⟨fun i => [w,⟨Q,qK⟩,⟨T,tK⟩].get i,fun _ => w⟩
  have all : Formula.satisfies (⟨Fin.elim0,ρ.free⟩ : Env L 0) mh_branch_rank_s.formula :=
    (smem_formula_l I src ne _ ⟨Fin.elim0,ρ.free⟩).mpr ((Structure.satisfiesSentence_iff _ _).mp sat ρ.free)
  have h := (Formula.satisfies_forallClosure_iff ρ.free mh_branch_rank_m).mp all ρ.bound
  rcases (mh_branch_rank_relative_l Z tr ne ρ).mp h
    ⟨rt_omega_l tr ne Z.1 w hw,(mh_tree_iff_l Z hw space).mpr tree⟩ with ⟨r,hr⟩ | ⟨a,R,rk⟩
  · exact ⟨r.val,r.property,(mh_path_iff_l Z hw space).mp hr⟩
  · obtain_dep ⟨q,fq,b⟩ := has
    exact (rk.no_branch_l Z hw space tree fq b).elim

/-- 在同一个工作模型内分离固定实数截面，再用整树二择句回收见证。 -/
theorem mh_projection_rank_capture_l {K c S ω Q F T x : M.Domain}
    (src : Smem_d I c K S) (tr : M.TransitiveSet K) (hw : M.IsOmega ω)
    (sep : Sep_schema_d (smdl_structure_l I (R := S) src.1.2.1))
    (sat : (smdl_structure_l I (R := S) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wK : M.mem ω K) (qK : M.mem Q K) (tK : M.mem T K) (xK : M.mem x K)
    (space : Fseq_space_d I ω Q F) (tree : Tree_d F T)
    (has : Tp_projection_d I ω ω Q F T x) : ∃ q, M.mem q K ∧ Mh_branch_d ω Q T x q := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  obtain_dep ⟨C,hs⟩ := mh_section_exists_l ext sep (⟨ω,wK⟩ : L.Domain) ⟨Q,qK⟩ ⟨T,tK⟩ ⟨x,xK⟩
  let ρ : Env L 5 := ⟨fun i => [⟨ω,wK⟩,⟨Q,qK⟩,⟨T,tK⟩,⟨x,xK⟩,C].get i,fun _ => C⟩
  let η : Env M 5 := image_env_l (Subtype.val : L.Domain → M.Domain) ρ
  have inner := (mh_section_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr hs
  have outer := (smem_delta_image_l I src tr (mh_section_delta_l ..) ρ).mp inner
  have sec : Mh_section_d ω Q T x C.val :=
    (mh_section_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp outer
  obtain_dep ⟨q,h⟩ := has
  have br := (mh_branch_iff_l Z hw space).mpr h
  have treeC := sec.tree_l Z space tree
  obtain_dep ⟨r,rK,fr,brC⟩ := mh_branch_rank_capture_l Z src tr hw sat wK qK C.property space treeC
    ⟨q,h.1,(sec.branch_l Z hw space h.1 br.2.1).mpr br⟩
  exact ⟨r,rK,(sec.branch_l Z hw space fr br.2.1).mp brC⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_ProjectionRank
