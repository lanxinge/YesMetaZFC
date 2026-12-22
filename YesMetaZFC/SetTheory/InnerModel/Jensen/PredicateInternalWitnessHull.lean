import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTaggedWitnesses

/-! # 用模型内公式刻画见证壳

只对真实的内部 Σ₁ 语法码要求取见证。沿统一局部真值式得到从外部
存在式封闭到内部封闭的方向，反向则编译每个给定的外部公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (l : M.Models KP) in
set_predicate Rw_hull_d / rw_hull_m (ω c X H) in M using l,l.1,(kp_pair_l l) :=
  ⟪H ⊆ X ∧ ω ⊆ H ∧ rd_closed_sat_l(H) ∧
    ∀ u ∈ H, ∀ a n F r, Ss1_formula_d(ω,a,n,F,r) → ∀ i ∈ ω, ∀ s ∈ H,
      (∃ y ∈ X, Ssk_wit_d(ω,c,X,u,a,i,s,y)) → ∃ y ∈ H, Ssk_wit_d(ω,c,X,u,a,i,s,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (hs : Spred_d I c X B R)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hw hs

theoremₛ Rnm_witnesses_d.internal_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (cl : Ra_closed_d B X) (hx : M.MemberSubset H X) (wh : M.MemberSubset ω H)
    (ch : Rd_closed_d H) (h : Rnm_witnesses_d k X R H hs.1.2.1) :
    Rw_hull_d k ω c X H := by
  refine ⟨hx,wh,ch,?_⟩
  rintro u uh a n F r ha i iw s sh ⟨y,yx,yes⟩
  have ah := rd_sformula_mem_l Z hw ch wh ha.1
  let η : Env N₀ 4 := ⟨fun j => [⟨u,hx _ uh⟩,⟨a,hx _ ah⟩,⟨i,hx _ (wh _ iw)⟩,⟨s,hx _ sh⟩].get j,
    fun _ => ⟨y,yx⟩⟩
  have args : ∀ j, M.mem (η.bound j).val H :=
    Fin.cases uh (Fin.cases ah (Fin.cases (wh i iw) (Fin.cases sh (fun j => j.elim0))))
  have read (z : N₀.Domain) : Formula.satisfies (η.push z) pr_swt_m ↔ Ssk_wit_d I ω c X u a i s z.val :=
    pr_swt_read_l Z hw oa lx hs cl (η.push z) ha iw
  obtain ⟨z,zh,hz⟩ := h pr_swt_sigma1_l pr_swt_closed_l η args ⟨⟨y,yx⟩,(read _).mpr yes⟩
  exact ⟨z.val,zh,(read z).mp hz⟩

theoremₛ Rw_hull_d.witnesses_l (tr : M.TransitiveSet X) (h : Rw_hull_d k ω c X H) :
    Rnm_witnesses_d k X R H hs.1.2.1 := by
  intro d φ pr cf η inside ex
  obtain_dep ⟨u,_,uw⟩ := hw.1.1
  have uh := h.2.1 u uw
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,read⟩ := pr_s1_query_l Z hw hs tr h.1 uh pr cf η inside
  have sh := rd_finite_seq_mem_l Z hw h.2.2.1 uh mw fn
  obtain ⟨y,hY⟩ := ex
  obtain_dep ⟨z,zh,hz⟩ := h.2.2.2 u uh a n F r ha i iw s sh ⟨y.val,y.property,(read y).mpr hY⟩
  exact ⟨⟨z,h.1 _ zh⟩,zh,(read _).mp hz⟩

theoremₛ Rw_hull_d.pair_l (tr : M.TransitiveSet X) (h : Rw_hull_d k ω c X H)
    (wh : M.mem w H) (tag : KPair_d M w x y) : M.mem x H ∧ M.mem y H :=
  Rnm_witnesses_d.pair_l Z hs tr h.1 (h.witnesses_l Z hw hs tr) wh tag

end YesMetaZFC.SetTheory.InnerModel
