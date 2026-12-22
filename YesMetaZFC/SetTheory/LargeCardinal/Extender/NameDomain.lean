import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameTruth
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer

/-! # 压低后的名字域

用单个三元组编码一个名字。支撑界 χ 是压扁层的实际序数高度，不是它的元素。
每份有限支撑都能以层内的一个序数为界，空支撑也能这样处理。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {W U ξ : M.Domain}

set_predicate Eg_word_d / eg_word_m (ω V d χ C p) in M using (Extensional M) :=
  ⟪∃ n q f, rd_triple0_sat_l(p,n,q,f) ∧ Eg_name_d(ω,V,d,χ,C,n,q,f)⟫

set_predicate Eg_denote_d / eg_denote_m (ω V j d χ C p y) in M using (Extensional M) :=
  ⟪∃ n q f, rd_triple0_sat_l(p,n,q,f) ∧ Eg_name_d(ω,V,d,χ,C,n,q,f) ∧ Ee_value_d(j,q,f,y)⟫

variable (l : M.Models KP) in
set_predicate Eg_word_at_d / eg_word_at_m (ω V d C p ξ q) in M using l,l.1 :=
  ⟪KP.ord0_sat_l(ξ) ∧ ∃ n ∈ ω, ∃ f ∈ V, rd_triple0_sat_l(p,n,q,f) ∧ Eg_code_d(ω,V,d,ξ,C,n,q,f)⟫

theoremₛ eg_word_at_delta_l {m} (ω V d C p ξ q : Term m) :
    (eg_word_at_m ω V d C p ξ q).IsDelta0 :=
  .conj (KP.ord0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..) (eg_code_delta_l ..))))

include Z in
theoremₛ eg_support_bound_l (hw : M.IsOmega ω) (lc : M.IsLimitOrdinal χ)
    (nw : M.mem n ω) (inj : Co_inj0_d n χ q) : ∃ ξ, M.mem ξ χ ∧ Co_inj0_d n ξ q := by
  obtain_dep ⟨B,ran,fin,sub⟩ := eg_range_l Z hw nw inj.1
  have join : M.IsUnionOf χ χ := fun t =>
    ⟨lc.2.2 t,fun ⟨s,sc,ts⟩ => lc.1.transitive s sc t ts⟩
  obtain_dep ⟨ξ,ic,old⟩ := ZF.finite_union_bound_l I Z hw lc.1 join lc.2.1 fin sub
  have fn := inj.1.retarget_l (C := ξ) fun i x ix => old x ((ran x).mpr ⟨i,ix⟩)
  exact ⟨ξ,ic,(co_inj0_iff_l k).mpr ⟨fn0_function_l k fn,((co_inj0_iff_l k).mp inj).2⟩⟩

theoremₛ eg_support_mono_l (l : M.Models KP) (inj : Co_inj0_d n ξ q) (sub : M.MemberSubset ξ χ) :
    Co_inj0_d n χ q := (co_inj0_iff_l l).mpr
  ⟨fn0_function_l l (inj.1.mono_target_l sub),((co_inj0_iff_l l).mp inj).2⟩

variable (hw : M.IsOmega ω) (ht : Ra_height_d χ W) (cw : Rd_closed_d W)
include Z hw ht cw

theoremₛ eg_support_mem_l (nw : M.mem n ω) (inj : Co_inj0_d n χ q) (wc : M.MemberSubset ω χ) :
    M.mem q W := rd_finite_seq_mem_l Z hw cw ((ht n).mp (wc n nw)).1 nw
      (fn0_function_l k (inj.1.mono_target_l (fun _ h => ((ht _).mp h).1)))

theoremₛ Eg_word_d.mem_l (lc : M.IsLimitOrdinal χ) (vw : M.MemberSubset V W)
    (word : Eg_word_d ω V d χ C p) : M.mem p W := by
  obtain_dep ⟨n,q,f,tag,nw,inj,fv,_⟩ := word
  have wc := hw.subset_limitOrdinal k lc
  exact cw .triple n q f ((ht n).mp (wc n nw)).1 (eg_support_mem_l Z hw ht cw nw inj wc)
    (vw _ fv) p (rd_triple_value_l Z.1 tag)

theoremₛ eg_word_iff_l (lc : M.IsLimitOrdinal χ) (ob : M.IsOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (dv : M.mem d V) :
    Eg_word_d ω V d χ C p ↔ ∃ ξ q, M.mem ξ W ∧ M.mem q W ∧ Eg_word_at_d ω V d C p ξ q := by
  constructor
  · rintro ⟨n,q,f,tag,nw,inj,fv,fn⟩
    obtain_dep ⟨ξ,ic,small⟩ := eg_support_bound_l Z hw lc nw inj
    exact ⟨ξ,q,((ht ξ).mp ic).1,eg_support_mem_l Z hw ht cw nw inj (hw.subset_limitOrdinal k lc),
      lc.1.mem ic,n,nw,f,fv,tag,(eg_code_iff_l Z hw ob lv dv).mpr ⟨nw,small,fv,fn⟩⟩
  · rintro ⟨ξ,q,iw,_,oi,n,nw,f,fv,tag,code⟩
    obtain_dep ⟨_,inj,_,fn⟩ := (eg_code_iff_l Z hw ob lv dv).mp code
    exact ⟨n,q,f,tag,nw,eg_support_mono_l k inj (lc.1.transitive ξ ((ht ξ).mpr ⟨iw,oi⟩)),fv,fn⟩

end YesMetaZFC.SetTheory.LargeCardinal
