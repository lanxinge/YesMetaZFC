import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 共尾图下额外谓词的唯一扩张

X 由 A 生成。另一个谓词 H 只须在 X 中有迹。将所有迹的像取并，
所得谓词在目标中仍有迹，且原图在带谓词语言中保持 Σ₁ 公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (co : Ra_cofinal_d Y j) (cl : Ra_closed_d H X)
include co cl

theoremₛ Ra_fin_map_d.unique_l (f : Ra_fin_map_d k X H Y B j)
    (g : Ra_fin_map_d k X H Y C j) (by' : M.MemberSubset B Y) (cy : M.MemberSubset C Y) : B = C := by
  have test y (yy : M.mem y Y) : M.mem y B ↔ M.mem y C := by
    obtain_dep ⟨U,V,uv,yv⟩ := co y yy
    obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k H U
    obtain_dep ⟨Q,_,pq⟩ := f.inject.1.2.2 P (cl.2 U (f.inject.1.input_mem_of_pairMember uv) _ cut)
    have a := f.cut uv pq cut
    have b := g.cut uv pq cut
    exact ⟨fun h => (b.1 y (a.2 y yv h)).2,fun h => (a.1 y (b.2 y yv h)).2⟩
  exact Z.1.eq_of_same_members B C fun y =>
    ⟨fun h => (test y (by' y h)).mp h,fun h => (test y (cy y h)).mpr h⟩

theoremₛ Ra_delta_map_d.expansion_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ty : M.TransitiveSet Y) (map : Ra_delta_map_d k X Y j)
    (ne : ∃ x, M.mem x X) (sub : M.MemberSubset H X) :
    ∃ G, M.MemberSubset G Y ∧ Ra_closed_d G Y ∧ Ra_fin_map_d k X H Y G j ∧
      Spred_s1_emb_d I X H Y G j ∧
      ∀ B, M.MemberSubset B Y → Ra_fin_map_d k X H Y B j → B = G := by
  obtain_dep ⟨G,gy,fin⟩ := map.trace_l Z ty H
  obtain_dep ⟨c,R,src⟩ := spred_exists_l I Z ne sub
  obtain_dep ⟨x,xx⟩ := ne
  obtain_dep ⟨y,yy,_⟩ := map.inject.1.2.2 x xx
  obtain_dep ⟨e,S,dst⟩ := spred_exists_l I Z ⟨y,yy⟩ gy
  exact ⟨G,gy,map.closed_l Z oa lx ty co cl fin,fin,
    ⟨c,R,e,S,src,dst,fin.sigma1_l Z ⟨α,oa,lx⟩ cl ty co src dst⟩,
    fun B by' g => g.unique_l Z co cl fin by' gy⟩

end YesMetaZFC.SetTheory.InnerModel
