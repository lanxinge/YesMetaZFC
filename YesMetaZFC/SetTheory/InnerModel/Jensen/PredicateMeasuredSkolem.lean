import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClosedImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalOperations
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredHull

/-! # 宏后继中的普通 Skolem 壳足以容纳有限测度程序

先在相对层的逆坍塌上读出谓词截取和有序对坐标。只要壳含有
前驱 W 和端点 d，则每张无参数运算图分别在壳内，因而也能在壳中应用。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω d U W Y P C γ O c R b u x p n : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_sw_closed_d.relative_l (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (ly : Ja_value_d U b Y)
    (sy : Spred_d I c Y U R) (og : M.IsOrdinal γ) (ord : Ra_order_value_d U γ Y O)
    (cl : Ra_sw_closed_d k ω U Y O C) (uc : M.mem u C) :
    Ra_closed_d U C ∧ ∀ ⦃p a b⦄, M.mem p C → KPair_d M p a b → M.mem a C ∧ M.mem b C := by
  obtain_dep ⟨_,_,sub⟩ := smdl_substructure_l I Z sy.1 cl.1 ⟨u,uc⟩
  have elem := cl.elementary_l Z hw ob ly og ord sy (fun _ _ => Iff.rfl) uc sub
  obtain_dep ⟨B,D,_,e,_,oa,lb,_,_,⟨_,_,_,_,src,dst,f⟩,bij,_⟩ :=
    ra_sigma1_hull_collapse_l Z hw ob ly sy sub elem
  have map := f.s0_l I
  have tr := ja_value_trans_l K lb
  have ty := ja_value_trans_l K ly
  have fin := map.fin_map_l k src dst tr ty
  have ran y : M.mem y C ↔ ∃ x, Rd_entry_d x y e :=
    ⟨fun yc => (bij.2 y yc).imp fun _ h => h.2,fun ⟨_,xy⟩ => bij.1.1.output_mem_of_pairMember xy⟩
  refine ⟨fin.closed_image_l Z (ja_value_closed_l K oa lb) ran,?_⟩
  intro p a b pc pair
  obtain_dep ⟨_,qp⟩ := (ran p).mp pc
  obtain_dep ⟨i,j,ia,jb,_⟩ := map.kpair_preimage_l k src dst tr ty qp pair
  exact ⟨(ran a).mpr ⟨i,ia⟩,(ran b).mpr ⟨j,jb⟩⟩

theoremₛ Ra_sw_closed_d.measured_l (t : Ra_measured_m k ω d U W Y P)
    (sy : Spred_d I c Y U R) (og : M.IsOrdinal γ) (ord : Ra_order_value_d U γ Y O)
    (cl : Ra_sw_closed_d k ω U Y O C) (pc : M.mem p C) (tag : Rd_triple_d p W d x) :
    M.mem x C ∧ Rd_closed_d C ∧
      ∀ ⦃n F a b⦄, Rd_entry_d n F P → M.mem a C → Rd_entry_d a b F → M.mem b C := by
  obtain ⟨closed,split⟩ := cl.relative_l Z t.omega t.next t.outer sy og ord pc
  obtain_dep ⟨q,dx,wq⟩ := tag
  obtain ⟨wc,qc⟩ := split pc wq
  obtain ⟨dc,xc⟩ := split qc dx
  refine ⟨xc,closed.1,?_⟩
  intro n F a b nf ac ab
  exact cl.apply_l Z t.omega t.next t.outer sy og ord (t.local_l Z closed wc dc nf) ac
    (fn0_function_l k (t.bound_l Z nf)).1 ab

end YesMetaZFC.SetTheory.InnerModel
