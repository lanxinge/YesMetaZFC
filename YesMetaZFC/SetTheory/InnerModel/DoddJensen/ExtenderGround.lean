import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 承载代表函数及其关系表的相对 Jensen 层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {κ Λ X A B D P V : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
/-- 只需要容纳 κ 的一个实际相对层。它不必是 ZF 模型。 -/
set_predicate Dj_host_d / dj_host_m (κ Λ) in M using l, l.1 :=
  ⟪κ ∈ Λ ∧ ∃ F a, KP.ord0_sat_l(a) ∧ Ja_value_d(F,a,Λ)⟫

namespace Dj_host_d
variable (h : Dj_host_d κ Λ)
include Z h

theoremₛ trans_l : M.TransitiveSet Λ := by
  obtain_dep ⟨_, _, _, lx⟩ := h.2
  exact ja_value_trans_l K lx

theoremₛ closed_l : Rd_closed_d Λ := by
  obtain_dep ⟨_, _, oa, lx⟩ := h.2
  exact (ja_value_closed_l K oa lx).1

theoremₛ product_l (ax : M.mem A Λ) (bx : M.mem B Λ) (prod : M.IsCartesianProduct I P A B) :
    M.mem P Λ := by
  apply h.closed_l Z .prod A B B ax bx bx P
  intro p
  exact (prod p).trans ⟨fun ⟨x,hx,y,hy,tag⟩ => ⟨x,y,hx,hy,tag⟩,
    fun ⟨x,y,hx,hy,tag⟩ => ⟨x,hx,y,hy,tag⟩⟩

theoremₛ cut_l (ax bx) (cut : Ra_cut_d A B X) : M.mem X Λ :=
  ((h.closed_l Z).with_pred_l k ax).2 B bx X cut

theoremₛ order_l {a} (dx : M.mem D Λ) (vx : M.mem V Λ) (oa : M.IsOrdinal a)
    (ld : Ja_value_d V a D) :
    ∃ b P, M.IsOrdinal b ∧ Ra_order_value_d V b D P ∧ M.mem P Λ := by
  obtain_dep ⟨b,P,ob,order⟩ := ja_order_rep_l Z oa ld
  exact ⟨b,P,ob,order,order.mem_l K (h.closed_l Z) (h.trans_l Z) vx dx ob⟩

theoremₛ relation_l (dx) {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (par : ∀ i, M.mem (ρ.bound i) Λ) :
    ∃ R, M.mem R Λ ∧ Rw_rel_d (φ.denote ρ) D R := by
  have tr := h.trans_l Z
  have cl := h.closed_l Z
  obtain_dep ⟨_,_,_,lev⟩ := h.2
  obtain_dep ⟨R,rel⟩ := rw_rel_exists_l k φ ρ D
  obtain_dep ⟨T,tl,_,rt⟩ := rw_rel_enclosed_l k cl tr φ ρ
    (fun i => ja_transitive_enclosure_l Z lev (par i)) (ja_transitive_enclosure_l Z lev dx) rel
  exact ⟨R,tr T tl R rt,rel⟩

end Dj_host_d

end YesMetaZFC.SetTheory.InnerModel
