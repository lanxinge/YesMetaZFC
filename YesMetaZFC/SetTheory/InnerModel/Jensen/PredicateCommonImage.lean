import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMapTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 共同低层的像上的谓词一致性

在每个旧界 C 内，两个图都必须把同一个源截面送到像界上的截面。
有界像之并上的任一点都能选到这样的界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_image_union_d.common_l (cl : Ra_closed_d D V)
    (left : Ra_fin_map_d k V D U B σ) (right : Ra_fin_map_d k X D Y E j)
    (agree : ∀ x, M.mem x V → ∀ y, Rd_entry_d x y σ → Rd_entry_d x y j)
    (union : Ra_image_union_d σ V T) :
    ∀ x, M.mem x T → (M.mem x B ↔ M.mem x E) := by
  intro x xt
  obtain_dep ⟨a,av,b,ab,xb⟩ := (union x).mp xt
  obtain_dep ⟨p,cut⟩ := ra_cut_exists_l k D a
  have pv := cl.2 a av p cut
  obtain_dep ⟨q,_,pq⟩ := left.inject.1.2.2 p pv
  have old := left.cut ab pq cut
  have new := right.cut (agree _ av _ ab) (agree _ pv _ pq) cut
  exact ⟨fun h => (new.1 x (old.2 x xb h)).2,fun h => (old.1 x (new.2 x xb h)).2⟩

theoremₛ Ra_delta_map_d.passive_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d D α X) (ty : M.TransitiveSet Y) (co : Ra_cofinal_d Y j)
    (map : Ra_delta_map_d k X Y j) (ne : ∃ x, M.mem x X) :
    ∃ A B, Ra_cut_d D X A ∧ M.MemberSubset B Y ∧ Ra_level_d B Y ∧
      Spred_s1_emb_d I X A Y B j ∧ Ra_fin_map_d k X D Y B j := by
  obtain_dep ⟨A,cut⟩ := ra_cut_exists_l k D X
  obtain_dep ⟨B,by',lev,emb,fin⟩ := map.active_l Z oa (ja_value_trace_l K oa lx cut) ty co hw ne
    (fun x h => (cut.1 x h).1)
  exact ⟨A,B,cut,by',lev,emb,fin.congr_l Z (ja_value_trans_l K lx) ty
    (fun x h => ⟨fun q => (cut.1 x q).2,cut.2 x h⟩) (fun _ _ => Iff.rfl)⟩

end YesMetaZFC.SetTheory.InnerModel
