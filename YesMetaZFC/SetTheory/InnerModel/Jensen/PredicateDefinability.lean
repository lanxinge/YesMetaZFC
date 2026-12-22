import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameRudimentary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDefinable

/-! # 相对 Jensen 宏后继上的名字消去

若 A 是 X = Jₐ[A] 的任意子集，下一层在 X 上恰好给出带内部有限参数的可定义子集。
定义一个后继层子集只需传入它的一个名字，公式和输入槽都允许非标准。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω X R E A α c U Y D Q y : M.Domain} (Z : M.Models ZF)
include Z

/-- 固定第二个输入，将二元内部公式的截面写成 Skolem 见证公式。
参数列恒取名字 y，随后只改写第一输入槽。 -/
theoremₛ ra_def_section_l (hw : M.IsOmega ω) (model : Smdl_d I c X R)
    (space : M.IsFunctionSpace I E ω X) (rel : Idf_rel_d I ω X R E Q)
    (yx : M.mem y X) (dx : M.MemberSubset D X)
    (cut : ∀ x, M.mem x U ↔ M.mem x D ∧ M.PairMember I x y Q) :
    Ra_def_subset_d I ω c X D U := by
  obtain_dep ⟨n,F,t,i,j,fn,tn,iw,jw,ne,read⟩ := rel
  obtain_dep ⟨a,pair⟩ := I.total F t
  have form : Sformula_d I ω a n F t := ⟨pair,fn,tn⟩
  obtain_dep ⟨b,jb,bw⟩ := hw.1.2 j jw
  obtainₛ s,sn,val := ⟪b ↦ y⟫ using I via yx
  obtain_dep ⟨f,fill,ff⟩ := senv_fill_exists_l I Z sn yx (ω := ω)
  have jy := (fill.2 j y).mpr ⟨jw,.inl ⟨jb.predecessor_mem,(val j y).mpr ⟨jb.predecessor_mem,rfl⟩⟩⟩
  refine ⟨a,n,F,t,b,s,y,i,form,bw,sn,yx,iw,fun x => (cut x).trans (and_congr_right fun xd => ?_)⟩
  obtain_dep ⟨g,upd,gg⟩ := senv_update_exists_l I Z ff iw (dx x xd)
  rw [ssk_wit_decode_l I Z.1 bw sn fill upd,satisfies_decode_l I Z.1 model form space]
  exact (read g ((space g).mpr gg) x y ((upd.2 i x).mpr (.inl ⟨rfl,rfl⟩))
    ((upd.2 j y).mpr (.inr ⟨Ne.symm ne,jy⟩))).symm

/-- 对一个有名字的集合，底层元素 x 的隶属测试就是在表中查询 ⟨0,x⟩ 与该名字。 -/
theoremₛ Ra_named_d.def_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
    (hs : Spred_d I c X y R) (space : M.IsFunctionSpace I E ω X)
    (h : Ra_named_d I ω X R E U) (ud : M.MemberSubset U D) (dx : M.MemberSubset D X) :
    Ra_def_subset_d I ω c X D U := by
  obtain_dep ⟨B,⟨_,_,f,Q,pres,base⟩,ub⟩ := h
  obtain_dep ⟨q,qx,qu⟩ := pres.2.1 U ub
  obtain_dep ⟨b,rfl,rfl,rfl,rfl,read⟩ := Idf_rel_d.unpack_l I hw space pres.2.2.1
  let k := ZF.modelsKP Z
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1
  have tag := ra_idf_tag_l Z (b := b) (ja_value_trans_l (ZF.models_kpi_l Z) lev) hs 0 (0 : Fin 3) 1
  let P := fun x z => ∃ p, M.mem p b.X ∧ Ra_tag_d 0 b.X p x ∧ M.PairMember I p z Q
  obtain_dep ⟨L,rel,_,edge⟩ := Idf_base_m.defines.relation_l Z (P := P) ((tag.and_l Z (read.call_l Z 0 2)).ex_l Z)
  refine ra_def_section_l Z hw hs.1 space rel qx dx ?_
  intro x
  constructor
  · intro xu
    have xd := ud x xu
    have xx := dx x xd
    obtain_dep ⟨p,px,t⟩ := cl.tag_l k 0 xx
    exact ⟨xd,(edge x q xx qx).mpr ⟨p,px,t,(pres.2.2.2 p q x U (base p px x xx t) qu).mpr xu⟩⟩
  · rintro ⟨xd,xq⟩
    have xx := dx x xd
    obtain_dep ⟨p,px,t,pq⟩ := (edge x q xx qx).mp xq
    exact (pres.2.2.2 p q x U (base p px x xx t) qu).mp pq

/-- 宏后继中落在 D 上的子集都可由底层的内部公式定义，不要求 D 本身在底层。 -/
theoremₛ ra_def_of_step_l {B} (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
    (step : Ja_step_d B X Y) (hs : Spred_d I c X B R)
    (uy : M.mem U Y) (ud : M.MemberSubset U D) (dx : M.MemberSubset D X) :
    Ra_def_subset_d I ω c X D U := by
  obtainₛ E,space := ⟪ω ⟶ X⟫ using I
  exact (ra_named_step_l Z hw oa lev hs space step uy).def_l Z hw oa lev hs space ud dx

section
local_alias "k" => ZF.modelsKP Z
local_alias "J" => kp_pair_l k

/-- 固定谓词提升式 (2.1) 的相对域版本。 -/
theoremₛ ja_step_def_iff_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
    (step : Ja_step_d A X Y) (hs : Spred_d J c X A R)
    (dy : M.mem D Y) (dx : M.MemberSubset D X) (ud : M.MemberSubset U D) :
    M.mem U Y ↔ Ra_def_subset_d J ω c X D U := by
  have cut := ra_cut_iff_l.mpr (fun z => (and_iff_right_of_imp (hs.2.1 z)).symm)
  exact ⟨fun uy => ra_def_of_step_l Z hw oa lev step hs uy ud dx,
    fun h => h.step_l Z hw oa lev step hs cut dy dx⟩

end
end YesMetaZFC.SetTheory.InnerModel
