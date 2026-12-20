import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestGeneration

/-! # 每一级的操作图和求值图都属于宏后继

图关系的两个自由输入可以改为一个有序对。由名字消去的反方向，一张给定的
可定义图就是宏后继的元素。因而在后继层上作通常的规范壳时，可以直接加入这张图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A B α X Y γ L c R n G H E Q U : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
  (hs : Spred_d I c X A R) (st : Ja_step_d B X Y) (cut : Ra_cut_d B X A)
include hw oa lev hs st cut

theoremₛ ra_idf_graph_mem_l (space : M.IsFunctionSpace I E ω X)
    (rel : M.IsSetRelationOn I Q X) (h : Idf_rel_d I ω X R E Q) : M.mem Q Y := by
  obtain_dep ⟨b,rfl,rfl,rfl,rfl,read⟩ := Idf_rel_d.unpack_l I hw space h
  have t := ja_base_l K oa lev hs.1.2.1
  have sub : M.MemberSubset Q b.X := by
    intro p pq
    obtain_dep ⟨x,y,code⟩ := rel.1 p pq
    obtain ⟨xx,yx⟩ := rel.2 x y ⟨p,code,pq⟩
    exact t.closed .opair x y x xx yx xx p (rd_opair_value_l Z.1 code)
  have pair := ra_idf_kpair_l Z (b := b) t.trans hs (2 : Fin 4) 1 0
  have body := ((pair.and_l Z (read.call_l Z 1 0)).ex_l Z).ex_l Z
  have test : b.test (fun p _ => M.mem p Q) := by
    refine body.congr_l ?_
    intro v _
    constructor
    · rintro ⟨x,_,y,_,code,q,xy,qQ⟩
      have eq : q = v 0 := kpair_unique_l M Z.1 xy code
      exact eq ▸ qQ
    · intro pq
      obtain_dep ⟨x,y,code⟩ := rel.1 _ pq
      have edge : M.PairMember I x y Q := ⟨_,code,pq⟩
      obtain ⟨xx,yx⟩ := rel.2 x y edge
      exact ⟨x,xx,y,yx,code,edge⟩
  obtain_dep ⟨S,defS,_,edge⟩ := Idf_base_m.defines.relation_l Z (P := fun p _ => M.mem p Q) test
  obtain_dep ⟨u,ux⟩ := t.nonempty
  have defQ : Ra_def_subset_d I b.ω c b.X b.X Q :=
    ra_def_section_l Z hw hs.1 space defS ux (fun _ h => h) fun p =>
      ⟨fun pq => ⟨sub p pq,(edge p u (sub p pq) ux).mpr pq⟩,fun h => (edge p u h.1 ux).mp h.2⟩
  have layer := ja_value_congr_l K oa lev fun x xx => (ra_cut_iff_l.mp cut x).trans (and_iff_right xx)
  exact defQ.step_l Z hw oa layer st hs cut (ja_step_spec_l K st).2.2 (fun _ h => h)

theoremₛ Ra_grade_d.mem_l (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (g : Ra_grade_d k ω A X L n G H) : M.mem G Y ∧ M.mem H Y := by
  obtainₛ D,space := ⟪ω ⟶ X⟫ using I
  have read {F} (fn : M.IsSetFunctionFromTo I F X X) (h : Idf_rel_d I ω X R D F) :=
    ra_idf_graph_mem_l Z hw oa lev hs st cut space
      ⟨fn.1.1,fun _ _ e => ⟨fn.input_mem_of_pairMember e,fn.output_mem_of_pairMember e⟩⟩ h
  obtain ⟨dg,dh⟩ := g.defines_l Z hw oa lev og ord hs space
  exact ⟨read g.functions_l.1 dg,read g.functions_l.2 dh⟩

omit st cut in
/-- 规范壳中给出的函数在壳中实参上的取值仍在壳中。 -/
theoremₛ Ra_sw_closed_d.apply_l {f x y} (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (h : Ra_sw_closed_d k ω A X L U) (fu : M.mem f U) (xu : M.mem x U)
    (fn : M.IsSetFunction I f) (xy : Rd_entry_d x y f) : M.mem y U := by
  have tr := ja_value_trans_l K lev
  have yx := (rd_entry_transitive_l tr (h.1 _ fu) xy).2
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let ρ : Env N 2 := ⟨Fin.cases ⟨x,h.1 _ xu⟩ (fun _ => ⟨f,h.1 _ fu⟩),fun _ => ⟨y,yx⟩⟩
  let φ := rd_entry0_m (.bound 1 : Term 3) .newest (.bound 2)
  have hd : φ.IsDelta0 := rd_entry0_delta_l ..
  have hc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have read (v : N.Domain) : Formula.satisfies (ρ.push v) (pr_base_m φ) ↔ Rd_entry_d x v.val f :=
    (pr_base_sat_l I k hs tr _ φ hd).trans (rd_entry0_sat_l Z.1 _ (.bound 1) .newest (.bound 2))
  obtain_dep ⟨v,vu,val⟩ := h.host_witness_l Z hw oa lev og ord hs (fun _ _ => Iff.rfl)
    fu (.bounded (.pure hd)) (pr_base_closed_l φ hc) ρ (Fin.cases xu (fun _ => fu))
    ⟨⟨y,yx⟩,(read ⟨y,yx⟩).mpr xy⟩
  exact fn.2 x _ _ ((read v).mp val) xy ▸ vu

end YesMetaZFC.SetTheory.InnerModel
