import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSelection

/-! # 带谓词层中构造序的比较
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R S d x y b A V n z h D p v α β B L T K : M.Domain}

/-- 一个实际的构造序初段。 -/
def Rs_segment_d (A V S : M.Domain) : Prop :=
  ∃ b, M.IsOrdinal b ∧ Ra_order_value_d A b V S

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
include Z oa lx

theoremₛ Rs_segment_d.mem_l (vx : M.mem V X) (seg : Rs_segment_d A V S) : M.mem S X := by
  haveₛ⟨_,p,_,_,_,hist⟩ := (ja_order_seg_cert_l Z oa lx vx (fun _ _ => Iff.rfl)).mpr seg
  exact (hist.2.1.mem_l M (ja_value_trans_l K lx) p.property).2

variable (hs : Spred_d I c X B R)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
include hs old

/-- 由构造谓词的截面和局部历史核验整个有序初段。 -/
theoremₛ rs_segment_l : Rs_def_d hs (n := 2) (fun v => Rs_segment_d A (v 0) (v 1)) := by
  haveₛ⟨z,zx⟩ := hs.1.2.1
  have seg : Rs_def_d hs (n := 6) (fun v => Ra_osc_d (v 0) (v 3) (v 2) (v 1) (v 4) (v 5)) :=
    rs_delta_l Z hs (ja_value_trans_l K lx) envₛ[z] (by rowₛ)
      (set! (D T p b V S _) ⟪⌜ra_osc_m⌝ₚ(D,b,p,T,V,S)⟫)
      (ra_osc_delta_l ..) (by closedₛ) (fun _ => ra_osc_sat_l k ..)
  have test := (old.reindex_l (Fin.cases (1 : Fin 6) (fun _ => 0))).and_l seg
  refine test.exists_l.exists_l.exists_l.exists_l.congr_l fun v inside =>
    Iff.trans ?_ (ja_order_seg_cert_l Z oa lx (inside 0) (fun _ _ => Iff.rfl))
  constructor
  · rintro ⟨b,bx,p,px,T,tx,D,dx,cap,hist⟩
    exact ⟨⟨b,bx⟩,⟨p,px⟩,⟨T,tx⟩,⟨D,dx⟩,cap,hist⟩
  rintro ⟨b,p,T,D,h⟩
  exact ⟨b.val,b.property,p.val,p.property,T.val,T.property,D.val,D.property,h⟩

/-- 比较两点只需一段包含右端点的序历史。 -/
theoremₛ rs_order_l (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β X L) :
    Rs_def_d hs (n := 2) (fun v => Rd_entry_d (v 0) (v 1) L) := by
  haveₛ⟨z,zx⟩ := hs.1.2.1
  have pair : Rs_def_d hs (n := 4) (fun v =>
      M.mem (v 3) (v 1) ∧ M.mem (v 2) (v 1) ∧ Rd_entry_d (v 2) (v 3) (v 0)) := by
    refine rs_delta_l Z hs (ja_value_trans_l K lx) envₛ[z] (by rowₛ)
      (set! (S V x y _) ⟪y ∈ V ∧ x ∈ V ∧ ⌜rd_entry0_m⌝ₚ(x,y,S)⟫)
      (.conj (.mem ..) (.conj (.mem ..) (rd_entry0_delta_l ..))) (by closedₛ) ?_
    intro v
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  have seg := (rs_segment_l Z oa lx hs old).reindex_l (Fin.cases (1 : Fin 4) (fun _ => 0))
  refine (seg.and_l pair).exists_l.exists_l.congr_l fun v inside => ⟨?_,?_⟩
  · rintro ⟨V,vx,S,_,⟨d,od,hv⟩,yv,xv,xy⟩
    exact ((ra_order_inside_l K od ob hv ord vx).2 _ _ yv).mpr ⟨xv,xy⟩
  intro xy
  haveₛ⟨d,V,vx,S,od,hv,yv⟩ := ja_order_cover_l Z oa lx (inside 1)
  have seg' : Rs_segment_d A V S := ⟨d,od,hv⟩
  exact ⟨V,vx,S,seg'.mem_l Z oa lx vx,seg',yv,((ra_order_inside_l K od ob hv ord vx).2 _ _ yv).mp xy⟩

end YesMetaZFC.SetTheory.InnerModel
