import YesMetaZFC.SetTheory.Descriptive.Coding.PrefixMap
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasurePairTree

section _merged_0_PrefixPullback
/-! # 沿同长前缀图拉回实际二坐标树 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

set_predicate Tp_pull_node_d / tp_pull_node_m (ω P Q g T b) in M :=
  ⟪∃ n ∈ ω, ∃ s t v w, Fn0_d(n,ω,s) ∧ Fn0_d(n,ω,t) ∧ Fn0_d(n,P,v) ∧ Fn0_d(n,Q,w) ∧
    rd_entry0_sat_l(s,t,g) ∧ w ∈ T ∧ Td_zip_d(s,v,b) ∧ Td_zip_d(t,v,w)⟫

set_predicate Tp_prefix_pull_d / tp_prefix_pull_m (ω P Q F g T R) in M :=
  ⟪∀ b, b ∈ R ↔ b ∈ F ∧ Tp_pull_node_d(ω,P,Q,g,T,b)⟫

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 原树与拉回树使用同一个标签字母表。实际分离后，按前缀图的单调性证明树封闭。 -/
theorem tp_prefix_pull_l {ω P Q F K g T : M.Domain}
    (r : Pf_map_d I ω K g) (real : Fseq_space_d I ω ω K)
    (space : Fseq_space_d I ω Q F) (tree : Tree_d F T) :
    ∃ R, Tree_d F R ∧ Tp_prefix_pull_d ω P Q F g T R := by
  let kp := ZF.modelsKP z
  let ρ : Env M 5 := ⟨fun i => [ω,P,Q,g,T].get i,fun _ => T⟩
  let φ : UnarySchema 5 := {code := closedₛ tp_pull_node_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest}
  obtain_dep ⟨R,sep⟩ := ZF.separation_exists_d z φ ρ F
  have out : Tp_prefix_pull_d ω P Q F g T R := fun b => (sep b).trans
    (and_congr_right fun _ => readₛ tp_pull_node_sat_l z.1 (ρ.push b) ..)
  refine ⟨R,⟨fun b h => ((out b).mp h).1,?_⟩,out⟩
  intro b hb a ha ab
  obtain_dep ⟨bF,n,nw,s,t,v,w,fs,ft,fv,fw,st,wT,zip,zip'⟩ := (out b).mp hb
  obtain_dep ⟨m,_,bf⟩ := (space b).mp bF
  have eq := zip.length_l z fs fv (fn0_of_function_l kp bf)
  subst m
  obtain_dep ⟨k,kw,af⟩ := (space a).mp ha
  have ac := (ds_restrict_iff_l I af bf.1).mpr ab
  have kn : M.MemberSubset k n := fun i ik => by
    obtain_dep ⟨p,_,ip⟩ := af.2.2 i ik
    exact bf.input_mem_of_pairMember ((ac.2 i p).mp ip).2
  obtain ⟨s₀,sc⟩ := ZF.exists_restriction z I s k
  obtain ⟨v₀,vc⟩ := ZF.exists_restriction z I v k
  obtain ⟨w₀,wc⟩ := ZF.exists_restriction z I w k
  have sf := fn0_function_l kp fs
  have tf := fn0_function_l kp ft
  have wf := fn0_function_l kp fw
  have s₁ := sc.isSetFunctionFromTo sf kn
  have v₁ := vc.isSetFunctionFromTo (fn0_function_l kp fv) kn
  have w₁ := wc.isSetFunctionFromTo wf kn
  have sub := (ds_restrict_iff_l I s₁ sf.1).mp sc
  obtain_dep ⟨t₀,_,st₀⟩ := r.function.2.2 s₀ ((real s₀).mpr ⟨k,kw,s₁⟩)
  have t₁ := r.length s₀ t₀ k st₀ kw (fn0_of_function_l kp s₁)
  have tc := (ds_restrict_iff_l I (fn0_function_l kp t₁) tf.1).mpr (r.mono _ _ _ _ st₀ st sub)
  have wt := tree.2 w wT w₀ ((space w₀).mpr ⟨k,kw,w₁⟩) ((ds_restrict_iff_l I w₁ wf.1).mp wc)
  exact (out a).mpr ⟨ha,k,kw,s₀,t₀,v₀,w₀,fn0_of_function_l kp s₁,t₁,fn0_of_function_l kp v₁,
    fn0_of_function_l kp w₁,st₀,wt,zip.restrict_l z sc vc ac,zip'.restrict_l z tc vc wc⟩

/-- 每层截面按原标签词逐点相同，允许任意长度，包括内部非标准有限长度。 -/
theorem Tp_prefix_pull_d.fiber_l {ω P Q F g T R n s t v : M.Domain}
    (r : Tp_prefix_pull_d ω P Q F g T R) (map : M.IsSetFunction I g)
    (space : Fseq_space_d I ω Q F) (pair : M.IsCartesianProduct I Q ω P)
    (nw : M.mem n ω) (fs : Fn0_d n ω s) (ft : Fn0_d n ω t) (fv : Fn0_d n P v)
    (st : Rd_entry_d s t g) :
    (∃ b, M.mem b R ∧ Fn0_d n Q b ∧ Td_zip_d s v b) ↔
    (∃ b, M.mem b T ∧ Fn0_d n Q b ∧ Td_zip_d t v b) := by
  constructor
  · rintro ⟨b,bR,fb,zip⟩
    obtain_dep ⟨_,m,_,s₀,t₀,v₀,w,fs₀,ft₀,fv₀,fw,st₀,wT,z₀,z₁⟩ := (r b).mp bR
    have eq := z₀.length_l z fs₀ fv₀ fb
    subst m
    have ⟨a,c⟩ := (zip.subset_l z fs fv fb z₀).mp (fun _ h => h)
    have ⟨a',c'⟩ := (z₀.subset_l z fs₀ fv₀ fb zip).mp (fun _ h => h)
    have es := z.1.eq_of_same_members s s₀ (fun x => ⟨a x,a' x⟩)
    have ev := z.1.eq_of_same_members v v₀ (fun x => ⟨c x,c' x⟩)
    subst s₀ v₀
    have et := map.2 s t₀ t st₀ st
    exact ⟨w,wT,fw,et ▸ z₁⟩
  · rintro ⟨w,wT,fw,zip⟩
    obtain_dep ⟨b,fb,z₀⟩ := td_zip_exists_l z pair fs fv
    exact ⟨b,(r b).mpr ⟨(space b).mpr ⟨n,nw,fn0_function_l (ZF.modelsKP z) fb⟩,
      n,nw,s,t,v,w,fs,ft,fv,fw,st,wT,z₀,zip⟩,fb,z₀⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_PrefixPullback

section _merged_1_PrefixPullbackProjection
/-! # 拉回树的分支逐层使用同一标签列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

theorem tp_zip_branch_l {ω A P Q F T x : M.Domain}
    (pair : M.IsCartesianProduct I Q A P) (fx : Fn0_d ω A x) :
    Tp_projection_d I ω A Q F T x ↔
    ∃ v b, Fn0_d ω P v ∧ Fn0_d ω Q b ∧ Td_zip_d x v b ∧ Branch_d F T b := by
  let kp := ZF.modelsKP z
  constructor
  · rintro ⟨b,bf,br,left⟩
    obtain_dep ⟨v,right⟩ := tp_right_l I z pair bf
    refine_pack ⟨v,b,fn0_of_function_l kp right.1,fn0_of_function_l kp bf,fun i p => ⟨?_,?_⟩,br⟩
    · intro ip
      obtain_dep ⟨a,_,c,_,ac⟩ := (pair p).mp (bf.output_mem_of_pairMember ip)
      exact ⟨a,c,(left.2 i a).mpr ⟨p,c,ip,ac⟩,(right.2 i c).mpr ⟨p,a,ip,ac⟩,ac⟩
    · rintro ⟨a,c,ia,ic,ac⟩
      obtain_dep ⟨q,d,iq,ad⟩ := (left.2 i a).mp ia
      obtain_dep ⟨r,u,ir,uc⟩ := (right.2 i c).mp ic
      have eq := bf.1.2 i _ _ iq ir
      have ed := (kpair_injective_l M (eq ▸ ad) uc).2
      exact kpair_unique_l M z.1 (ed ▸ ad) ac ▸ iq
  · rintro ⟨v,b,fv,fb,zip,br⟩
    refine ⟨b,fn0_function_l kp fb,br,fn0_function_l kp fx,fun i a => ⟨?_,?_⟩⟩
    · intro ia
      obtain_dep ⟨c,_,ic⟩ := fv.2.1 i (fx.bound_l ia).1
      obtain_dep ⟨p,ac⟩ := (I).total a c
      exact ⟨p,c,(zip i p).mpr ⟨a,c,ia,ic,ac⟩,ac⟩
    · rintro ⟨p,c,ip,ac⟩
      obtain_dep ⟨a',c',ia,_,ac'⟩ := (zip i p).mp ip
      exact (kpair_injective_l M ac' ac).1 ▸ ia

private theorem tp_zip_cut_l {ω n P Q x v b s a T : M.Domain}
    (fx : Fn0_d ω ω x) (fv : Fn0_d ω P v) (fb : Fn0_d ω Q b) (zip : Td_zip_d x v b)
    (sub : M.MemberSubset n ω) (fs : Fn0_d n ω s) (fa : Fn0_d n P a)
    (sx : M.MemberSubset s x) (av : M.MemberSubset a v) :
    (∃ q, M.mem q T ∧ M.IsRestrictionOf I q b n) ↔
    (∃ q, M.mem q T ∧ Fn0_d n Q q ∧ Td_zip_d s a q) := by
  let kp := ZF.modelsKP z
  have bf := fn0_function_l kp fb
  constructor
  · rintro ⟨q,qT,qc⟩
    exact ⟨q,qT,fn0_of_function_l kp (qc.isSetFunctionFromTo bf sub),zip.restrict_l z
      ((ds_restrict_iff_l I (fn0_function_l kp fs) (fn0_function_l kp fx).1).mpr sx)
      ((ds_restrict_iff_l I (fn0_function_l kp fa) (fn0_function_l kp fv).1).mpr av) qc⟩
  · rintro ⟨q,qT,fq,h⟩
    exact ⟨q,qT,(ds_restrict_iff_l I (fn0_function_l kp fq) bf.1).mpr
      ((h.subset_l z fs fa fq zip).mpr ⟨sx,av⟩)⟩

/-- 两边的分支使用同一个无限标签列，所以树投影是原投影的精确逆像。 -/
theorem Tp_prefix_pull_d.projection_l {ω P Q F K g T R x y : M.Domain}
    (pull : Tp_prefix_pull_d ω P Q F g T R) (r : Pf_map_d I ω K g) (hw : M.IsOmega ω)
    (real : Fseq_space_d I ω ω K) (space : Fseq_space_d I ω Q F)
    (pair : M.IsCartesianProduct I Q ω P) (fx : Fn0_d ω ω x) (fy : Fn0_d ω ω y)
    (ev : Pf_eval_d g x y) : Tp_projection_d I ω ω Q F R x ↔ Tp_projection_d I ω ω Q F T y := by
  let kp := ZF.modelsKP z
  have branch {v b w : M.Domain} (fv : Fn0_d ω P v) (fb : Fn0_d ω Q b) (fw : Fn0_d ω Q w)
      (bx : Td_zip_d x v b) (wy : Td_zip_d y v w) : Branch_d F R b ↔ Branch_d F T w := by
    refine Iff.trans (tree_branch_l I z hw space (fn0_function_l kp fb))
      (Iff.trans ?_ (tree_branch_l I z hw space (fn0_function_l kp fw)).symm)
    refine forall_congr' fun n => forall_congr' fun nw => ?_
    obtain_dep ⟨s,t,fs,ft,sx,ty,st⟩ := r.cut_l z hw real fx ev nw
    have vf := fn0_function_l kp fv
    obtain_dep ⟨a,af,ac,_⟩ := ds_prefix_l I z hw vf nw
    have fa := fn0_of_function_l kp af
    have av := (ds_restrict_iff_l I af vf.1).mp ac
    have sub := hw.transitive kp n nw
    exact (tp_zip_cut_l z fx fv fb bx sub fs fa sx av).trans
      ((pull.fiber_l z r.function.1 space pair nw fs ft fa st).trans
        (tp_zip_cut_l z fy fv fw wy sub ft fa ty av).symm)
  refine Iff.trans (tp_zip_branch_l z pair fx) (Iff.trans ?_ (tp_zip_branch_l z pair fy).symm)
  constructor
  · rintro ⟨v,b,fv,fb,bx,h⟩
    obtain_dep ⟨w,fw,wy⟩ := td_zip_exists_l z pair fy fv
    exact_pack ⟨v,w,fv,fw,wy,(branch fv fb fw bx wy).mp h⟩
  · rintro ⟨v,w,fv,fw,wy,h⟩
    obtain_dep ⟨b,fb,bx⟩ := td_zip_exists_l z pair fx fv
    exact_pack ⟨v,b,fv,fb,bx,(branch fv fb fw bx wy).mpr h⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_PrefixPullbackProjection
