import YesMetaZFC.Model.SetTheory.Embedding.FiniteSyntaxTable
import YesMetaZFC.Model.SetTheory.Embedding.FiniteSupport
import YesMetaZFC.SetTheory.HereditarySequences
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryHull

/-! # 正则遗传层中完整初等图的真值表

有限序列域和真值关系都属于 Hχ。给定的辅助见证 g 与初等图放在同一个界内，
故一次存在量词反射即可保留两者间的有界约束。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable {J J' : M.Domain}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wc : M.mem ω χ)
    (hh : H_d I χ H)
include hw reg wc hh

private theoremₛ h_sequence_l (xh : M.mem X H) (s : Sft_fseq_d ω X J) : M.mem J H := by
  obtain_dep ⟨K,kh,space⟩ := ZFC.h_fseq_l C hw reg wc hh xh
  exact Z.1.eq_of_same_members K J (fun z => (space z).trans (((sft_fseq_iff_l Z hw).mp s z).symm)) ▸ kh

private theoremₛ h_structure_l (xh : M.mem X H) (m : Smdl_d I c X R) : M.mem c H ∧ M.mem R H := by
  have rh := ZFC.h_relation_l C hw reg wc hh xh xh ((smdl0_iff_l k).mpr m).2.2
  exact ⟨ZFC.h_kpair_l C hw reg wc hh m.1 xh rh,rh⟩

theoremₛ h_list_l (l : List M.Domain) (all : ∀ x ∈ l, M.mem x H) :
    ∃ D, M.mem D H ∧ ∀ x ∈ l, M.mem x D := by
  induction l with
  | nil => exact ⟨ω,ZF.h_ordinal_l I Z reg.isLimitOrdinal hh wc,fun _ he => (List.not_mem_nil he).elim⟩
  | cons a l ih =>
    obtain_dep ⟨T,th,old⟩ := ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
    obtain_dep ⟨D,dh,add⟩ := rd_insert_closed_l k (ra_h_closed_l C hw reg hh wc H).1 th (all a (by simp))
    exact ⟨D,dh,fun x h => (add x).mpr ((List.mem_cons.mp h).elim Or.inr (fun t => Or.inl (old x t)))⟩

theoremₛ Spred_emb_d.h_chart_l (L : M.Domain) (codes : Scode_d I ω E)
    (eh : M.mem E H) (xh : M.mem X H) (yh : M.mem Y H) (gh : M.mem g H)
    (emb : Spred_emb_d I ω X A Y B j) :
    ∃ D, M.mem D H ∧ M.mem j D ∧ M.mem g D ∧ Sft_copy_d k ω L E X A Y B j D := by
  obtain_dep ⟨c,R,d,S,src,dst,arrow⟩ := emb
  obtain_dep ⟨J,V,T,U,check⟩ := smap_chart_exists_l Z hw (L := L) codes src.1 dst.1 arrow
  obtain ⟨ch,rh⟩ := h_structure_l C hw reg wc hh xh src.1
  obtain ⟨dh,sh⟩ := h_structure_l C hw reg wc hh yh dst.1
  have jh := ZFC.h_relation_l C hw reg wc hh xh yh check.2.2.1.1
  have jh' := h_sequence_l C hw reg wc hh xh check.1
  have vh := h_sequence_l C hw reg wc hh yh check.2.1
  have th := ZFC.h_relation_l C hw reg wc hh eh jh' check.2.2.2.1
  have uh := ZFC.h_relation_l C hw reg wc hh eh vh check.2.2.2.2.1
  obtain_dep ⟨D,hd,all⟩ := h_list_l C hw reg wc hh [j,g,c,R,d,S,J,V,T,U] (by
    simp only [List.forall_mem_cons]
    exact ⟨jh,gh,ch,rh,dh,sh,jh',vh,th,uh,fun _ h => (List.not_mem_nil h).elim⟩)
  exact ⟨D,hd,all j (by simp),all g (by simp),c,all c (by simp),R,all R (by simp),
    d,all d (by simp),S,all S (by simp),(spred0_iff_l k).mpr src,(spred0_iff_l k).mpr dst,
    J,all J (by simp),V,all V (by simp),T,all T (by simp),U,all U (by simp),check⟩

/-- 公式域和程序码表一同放进界中。读回只需给定的 ω。 -/
theoremₛ Spred_emb_d.h_map_l (xh : M.mem X H) (yh : M.mem Y H) (gh : M.mem g H)
    (emb : Spred_emb_d I ω X A Y B j) :
    ∃ D, M.mem D H ∧ M.mem j D ∧ M.mem g D ∧ Sft_map_d k ω X A Y B j D := by
  obtainₛ P,prod := ⟪ω ×ₖ ω⟫
  obtainₛ L,ops := ⟪ω ×ₖ P⟫
  obtain_dep ⟨F,codes⟩ := scode_exists_l I Z hw
  obtain ⟨ph,lh,fh⟩ := scode_h_l C hw reg wc hh prod ops codes
  obtain_dep ⟨J,jh,space⟩ := ZFC.h_fseq_l C hw reg wc hh lh
  obtainₛ E,pairs := ⟪J ×ₖ ω⟫
  have eh := ZFC.h_product_l C hw reg wc hh jh (ZF.h_ordinal_l I Z reg.isLimitOrdinal hh wc) pairs
  have lang := (sft_language_iff_l Z hw prod ops space pairs).mpr codes
  obtain_dep ⟨T,th,jt,_,cert⟩ := emb.h_chart_l C hw reg wc hh L codes fh xh yh gh
  have jmem := ZF.h_transitive_l I Z hh T th j jt
  obtain_dep ⟨D,dh,all⟩ := h_list_l C hw reg wc hh [j,g,P,L,J,E,F,T] (by
    simp only [List.forall_mem_cons]
    exact ⟨jmem,gh,ph,lh,jh,eh,fh,th,fun _ h => (List.not_mem_nil h).elim⟩)
  exact ⟨D,dh,all j (by simp),all g (by simp),P,all P (by simp),L,all L (by simp),J,all J (by simp),
    E,all E (by simp),F,all F (by simp),T,all T (by simp),lang,cert⟩

end YesMetaZFC.SetTheory.Internal
