import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveStructure

/-! # 把六参数的被动解释扩张到原活动语言

再取 d、ω 和 b 的名字，原始活动谓词便可在同一低片段中逐项核验。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {A W R e S χ β X Y j L F E B d' : M.Domain}
variable (hs : Spred_d I e W R S)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
variable (ρ : Env N 4)
local_alias "ω" => (ρ.bound 0).val
local_alias "V" => (ρ.bound 1).val
local_alias "d" => (ρ.bound 2).val
local_alias "C" => (ρ.bound 3).val

variable {a x n q c T Q : M.Domain} (dst : Spred_d I c X Q T)
local_alias "U" => smdl_structure_l I (R := T) dst.1.2.1
variable {P r : N.Domain} {D : UnarySchema 6} {G : BinarySchema 6}
local_alias "σ" => (ρ.push P).push r


variable (hw : M.IsOmega ω) (tw : M.TransitiveSet W)
    (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V) (agree : Ra_agree_d d V X)
    (cv : M.mem C V) (src : Eg_source_d ω d X) (emb : Ra_delta_map_d k X Y j)
    (crit : Wd_crit_d I X j d d') (lim : M.IsLimitOrdinal L) (ht : Ra_height_d L X)
    (ld : M.MemberSubset L d') (trace : Eg_trace_d ω d L X j F)
    (cl : M.mem χ L) (piece : Eg_piece_d ω χ F V R)
    (read : Iq_read_d (N := U) D G σ (fun p x => Eg_denote_d ω V j d χ C p.val x.val))
    (ic : Eg_denote_d ω V j d χ C r.val χ)
include hw tw ob lv agree cv src emb crit lim ht ld trace cl piece read ic

theoremₛ eg_expand_l (lx : InnerModel.Ja_value_d A L X) (cut : Ra_cut_d A X Q)
    (bc : M.mem β χ) :
    ∃ H e' S', Eg_active_d ω A X d β χ L F H ∧ ∃ full : Spred_d I e' X H S',
      ∃ τ : Env N 9, ∃ D' G', Iq_read_d (N := smdl_structure_l I (R := S') full.1.2.1) D' G' τ
        (fun p x => Eg_denote_d ω V j d χ C p.val x.val) := by
  have ch := (ht χ).mp cl
  have wx := ((ht ω).mp (KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z emb)) lim.1.transitive ((ht d).mpr ⟨crit.source,crit.ordinal⟩))).1
  let b : U.Domain := ⟨β,((ht β).mp (lim.1.transitive χ cl β bc)).1⟩
  obtain_dep ⟨i₁,id'⟩ := read.onto ⟨d,crit.source⟩
  obtain_dep ⟨i₀,iw⟩ := read.onto ⟨ω,wx⟩
  obtain_dep ⟨i₂,ib⟩ := read.onto b
  obtain_dep ⟨ψ,query⟩ := eg_active_formula_l Z hs ρ dst hw tw ob lv agree cv src emb crit lim ht
    ld trace (lim.1.transitive χ cl) piece read iw id'
  let f := fun (p : N.Domain) x => Eg_denote_d ω V j d χ C p.val x
  let η := (σ.push i₁).push i₀
  have test : Iq_def_d (N := U) η (fun p x => f p x.val)
      (fun y : Fin 2 → U.Domain =>
        Eg_valid_d ω d L (y 0).val (y 1).val ∧ Eg_hit_d F (y 0).val (y 1).val) :=
    iq_binary_l (H := fun (a x : U.Domain) => Eg_valid_d ω d L a.val x.val ∧ Eg_hit_d F a.val x.val) ψ query
  obtain_dep ⟨_,_,r₁⟩ := read.extra_l i₁
  obtain_dep ⟨_,_,r₂⟩ := r₁.extra_l i₀
  have all := eg_star_def_l Z (name := f) dst lim.1 lx ht r₂ hw cut wx crit.source ch.1 cl trace
    (i₀ := 0) (i₁ := 1) (i₂ := 2) iw id' ic test
  have star := all.fix_l (x := i₂) (z := b) ib
  obtain_dep ⟨D',_,r₃⟩ := r₂.extra_l i₂
  obtain_dep ⟨H,act⟩ := eg_active_exists_l Z ω A X d β χ L F
  obtain_dep ⟨e',S',full⟩ := spred_exists_l I Z ⟨d,crit.source⟩
    (show M.MemberSubset H X from fun p h => ((act p).mp h).1)
  exact ⟨H,e',S',act,full,η.push i₂,D',
    act.interpret_l Z (name := f) dst r₃ src.transitive cut full star⟩

end YesMetaZFC.SetTheory.LargeCardinal
