import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullback

/-! # 拉回树的分支逐层使用同一标签列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP z)

theorem tp_zip_branch_l {ω A P Q F T x : M.Domain}
    (pair : M.IsCartesianProduct I Q A P) (fx : Fn0_d ω A x) :
    Tp_projection_d I ω A Q F T x ↔
    ∃ v b, Fn0_d ω P v ∧ Fn0_d ω Q b ∧ Td_zip_d x v b ∧ Branch_d F T b := by
  let kp := ZF.modelsKP z
  constructor
  · rintro ⟨b,bf,br,left⟩
    obtain ⟨v,right⟩ := tp_right_l I z pair bf
    refine ⟨v,b,fn0_of_function_l kp right.1,fn0_of_function_l kp bf,fun i p => ⟨?_,?_⟩,br⟩
    · intro ip
      obtain ⟨a,_,c,_,ac⟩ := (pair p).mp (bf.output_mem_of_pairMember ip)
      exact ⟨a,c,(left.2 i a).mpr ⟨p,c,ip,ac⟩,(right.2 i c).mpr ⟨p,a,ip,ac⟩,ac⟩
    · rintro ⟨a,c,ia,ic,ac⟩
      obtain ⟨q,d,iq,ad⟩ := (left.2 i a).mp ia
      obtain ⟨r,u,ir,uc⟩ := (right.2 i c).mp ic
      have eq := bf.1.2 i _ _ iq ir
      have ed := (kpair_injective_l M (eq ▸ ad) uc).2
      exact kpair_unique_l M z.1 (ed ▸ ad) ac ▸ iq
  · rintro ⟨v,b,fv,fb,zip,br⟩
    refine ⟨b,fn0_function_l kp fb,br,fn0_function_l kp fx,fun i a => ⟨?_,?_⟩⟩
    · intro ia
      obtain ⟨c,_,ic⟩ := fv.2.1 i (fx.bound_l ia).1
      obtain ⟨p,ac⟩ := (I).total a c
      exact ⟨p,c,(zip i p).mpr ⟨a,c,ia,ic,ac⟩,ac⟩
    · rintro ⟨p,c,ip,ac⟩
      obtain ⟨a',c',ia,_,ac'⟩ := (zip i p).mp ip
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
    obtain ⟨s,t,fs,ft,sx,ty,st⟩ := r.cut_l z hw real fx ev nw
    have vf := fn0_function_l kp fv
    obtain ⟨a,af,ac,_⟩ := ds_prefix_l I z hw vf nw
    have fa := fn0_of_function_l kp af
    have av := (ds_restrict_iff_l I af vf.1).mp ac
    have sub := hw.transitive kp n nw
    exact (tp_zip_cut_l z fx fv fb bx sub fs fa sx av).trans
      ((pull.fiber_l z r.function.1 space pair nw fs ft fa st).trans
        (tp_zip_cut_l z fy fv fw wy sub ft fa ty av).symm)
  refine Iff.trans (tp_zip_branch_l z pair fx) (Iff.trans ?_ (tp_zip_branch_l z pair fy).symm)
  constructor
  · rintro ⟨v,b,fv,fb,bx,h⟩
    obtain ⟨w,fw,wy⟩ := td_zip_exists_l z pair fy fv
    exact ⟨v,w,fv,fw,wy,(branch fv fb fw bx wy).mp h⟩
  · rintro ⟨v,w,fv,fw,wy,h⟩
    obtain ⟨b,fb,bx⟩ := td_zip_exists_l z pair fx fv
    exact ⟨v,b,fv,fb,bx,(branch fv fb fw bx wy).mpr h⟩

end YesMetaZFC.SetTheory.LargeCardinal
