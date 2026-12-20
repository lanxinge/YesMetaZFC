import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestHull

/-! # 测试闭壳的一级初等性与坍塌

从带标记的全函数恢复规范见证。壳不必传递，但含有全部自然数且对 rud 封闭，
所以内部公式码和内部有限参数列确实在壳中。低支撑关系的每个有序对都被固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R n G H U s i : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
  (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (hs : Spred_d I c X A R)
  (g : Ra_grade_d k ω A X L n G H) (cl : Ra_tclosed_d X G U) (wu : M.MemberSubset ω U)
include hw oa lev og ord hs g cl wu

theoremₛ Ra_tclosed_d.skolem_l : Ra_sw_closed_d k ω A X L U := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨e,empty,ew⟩ := hw.1.1
  obtainₛ E,space := ⟪ω ⟶ X⟫ using I
  obtain_dep ⟨F,T,base,_⟩ := ra_grade_exists_l Z hw oa lev og ord hs space e ew
  have closed := cl.lower_l Z hw t base g (fun x xe => (empty x xe).elim)
  have flag := base.zero_l empty
  have rud := cl.2.1
  refine ⟨cl.1,?_⟩
  intro u uu a m P r ha j jw b bw f fn x xx val
  have au := rd_sformula_mem_l Z hw rud wu ha.1
  have fu := rd_finite_seq_mem_l Z hw rud uu bw fn
  obtain_dep ⟨p,pu,jf⟩ := rud.pair_l k (wu j jw) fu
  obtain_dep ⟨v,vu,ap⟩ := rud.pair_l k au pu
  obtain_dep ⟨q,qu,uv⟩ := rud.pair_l k uu vu
  obtain_dep ⟨o,_,qo⟩ := flag.1.2.2 q (cl.1 q qu)
  have ans := flag.decode_l t.trans (show Rd_quad_d q u a j f from ⟨p,jf,v,ap,uv⟩) qo
  have wo := (ra_order_coherence_l K og ord).2.1
  have single := ans.success_l (fun _ _ _ _ h l => h.unique_l l wo) xx val
  have ou := closed.2.2 q qu o qo
  exact rud .union o o o ou ou ou x (ra_unwrap_l single)

/-- 逆坍塌逐点固定传递种子 s，固定关系 A，且坍塌层仍使用同一谓词。 -/
theoremₛ Ra_tclosed_d.collapse_l (ts : M.TransitiveSet s) (su : M.MemberSubset s U)
    (is' : M.MemberSubset i s) (rel : M.IsSetRelationOn I A i) (au : M.mem A U) :
    ∃ b B j, M.IsOrdinal b ∧ Ja_value_d A b B ∧ M.MemberSubset b α ∧
      Spred_s1_emb_d I B A X A j ∧ M.IsSetBijectionFromTo I j B U ∧
      (∀ x, M.mem x s → Rd_entry_d x x j) ∧ Rd_entry_d A A j := by
  have sw := cl.skolem_l Z hw oa lev og ord hs g wu
  obtain_dep ⟨d,S,sub⟩ := smdl_substructure_l I Z hs.1 cl.1 ⟨A,au⟩
  have elem := sw.elementary_l Z hw oa lev og ord hs (fun _ _ => Iff.rfl) au sub
  obtain_dep ⟨B,D,F,j,b,ob,lb,ba,iso,emb,bij,inv,pred⟩ := ra_sigma1_hull_collapse_l Z hw oa lev hs sub elem
  have tb := ja_value_trans_l K lb
  have tx := ja_value_trans_l K lev
  have rb := (ja_value_closed_l K ob lb).1
  have fixed x (xs : M.mem x s) : Rd_entry_d x x j := by
    obtain_dep ⟨y,_,xy⟩ := iso.function.2.1 x (su x xs)
    have eq := mc_fixed_transitive_l K ts su xs (iso.toMc_map_d.canonical_l K tb xy)
    exact (inv x x).mpr (eq.symm ▸ xy)
  obtain_dep ⟨e,Q,c',R',dst,src,h⟩ := emb
  have f := h.s0_l I
  have low x (xi : M.mem x i) := fixed x (is' x xi)
  have pair x (xa : M.mem x A) : Rd_entry_d x x j := by
    obtain_dep ⟨u,v,code⟩ := rel.1 x xa
    obtain ⟨ui,vi⟩ := rel.2 u v ⟨x,code,xa⟩
    exact f.low_pair_l Z dst src tb tx low rb ui vi code
  have eq : D = A := by
    apply Z.1.eq_of_same_members
    intro y
    refine (pred y).trans ⟨?_,fun ya => ⟨y,ya,(inv y y).mp (pair y ya)⟩⟩
    rintro ⟨x,xa,xy⟩
    exact f.inject.2 x y x (pair x xa) ((inv x y).mpr xy) ▸ xa
  obtain_dep ⟨a,_,aa⟩ := bij.2 A au
  obtainₛ W,sq := ⟪i ×ₖ i⟫
  have aw : M.MemberSubset A W := by
    intro x xa
    obtain_dep ⟨u,v,code⟩ := rel.1 x xa
    obtain ⟨ui,vi⟩ := rel.2 u v ⟨x,code,xa⟩
    exact (sq x).mpr ⟨u,ui,v,vi,code⟩
  have same := f.low_relation_l Z dst src tb tx low rb sq aa aw
  subst D a
  exact ⟨b,B,j,ob,lb,ba,⟨e,Q,c',R',dst,src,h⟩,bij,fixed,aa⟩

end YesMetaZFC.SetTheory.InnerModel
