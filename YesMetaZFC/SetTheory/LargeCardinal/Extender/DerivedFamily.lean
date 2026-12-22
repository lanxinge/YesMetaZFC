import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedAgreement

/-! # 从共同低层上的图导出长测度族

只需给出低层 V 上的有界嵌入 π。对每个支撑 a，取成员条件 a∈π(X)。
用差集及包含关系的有界转移证明超滤性，再由小子集一致性让同一族测度
作用于更大的源。支撑长度允许在模型中为非标准自然数。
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
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}

open FilterZF

variable (map : Ra_delta_map_d k V W π)
include map

private theoremₛ ed_diff_l (ff : Ed_filter_d I π a D U) (cl : Rd_closed_d V)
    (pv : M.mem P V) (qv : M.mem Q V) (pd : M.MemberSubset P D) (qd : M.MemberSubset Q D)
    (diff : Rd_fun_d .diff P Q P R) : M.mem R U ↔ M.mem P U ∧ ¬ M.mem Q U := by
  obtain_dep ⟨S,_,ps⟩ := map.inject.1.2.2 P pv
  obtain_dep ⟨T,_,qt⟩ := map.inject.1.2.2 Q qv
  obtain_dep ⟨B,_,rb⟩ := map.inject.1.2.2 R (cl .diff P Q P pv qv pv R diff)
  have im : Rd_fun_d .diff S T S B := by
    transferₛ from diff via map.delta using [ps,qt,ps,rb,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
  have rd : M.MemberSubset R D := fun x h => pd _ ((diff x).mp h).1
  rw [ed_filter_member_l I map.inject.1.1 ff rd rb,ed_filter_member_l I map.inject.1.1 ff pd ps,
    ed_filter_member_l I map.inject.1.1 ff qd qt]
  exact im a

theoremₛ Ed_filter_d.source_l (cl : Rd_closed_d V) (dd : Rd_entry_d D D' π)
    (ad : M.mem a D') (ff : Ed_filter_d I π a D U) : Sf_ultra_d V D U := by
  have dv := map.inject.1.input_mem_of_pairMember dd
  have small t (h : M.mem t U) := ((ff t).mp h).1
  have inside t (h : M.mem t U) : M.mem t V := by
    obtain_dep ⟨_,_,e,_⟩ := (ff t).mp h
    exact map.inject.1.input_mem_of_pairMember e
  have top := (ff D).mpr ⟨fun _ h => h,D',dd,ad⟩
  refine ⟨⟨small,top,?_⟩,?_,?_,?_⟩
  · intro P Q pu qu
    have pv := inside _ pu
    have qv := inside _ qu
    obtain_dep ⟨T,tv,diff⟩ := cl.exists_l k .diff pv qv pv
    obtain_dep ⟨R,_,meet⟩ := cl.exists_l k .diff pv tv pv
    have pd := small _ pu
    have td : M.MemberSubset T D := fun x h => pd _ ((diff x).mp h).1
    have no (tu : M.mem T U) := ((ed_diff_l Z map ff cl pv qv pd (small _ qu) diff).mp tu).2 qu
    exact ⟨R,(ed_diff_l Z map ff cl pv tv pd td meet).mpr ⟨pu,no⟩,fun x h => ((meet x).mp h).1,
      fun x h => Classical.byContradiction fun g =>
        ((meet x).mp h).2 ((diff x).mpr ⟨((meet x).mp h).1,g⟩)⟩
  · intro P pu
    obtain_dep ⟨_,Q,pq,aq⟩ := (ff P).mp pu
    apply Classical.byContradiction
    intro bad
    have zero : Num_d 0 P := fun x h => bad ⟨x,h⟩
    have empty : Num_d 0 Q := by
      transferₛ from zero via map.delta using [pq,num0_delta_l,num0_closed_l 0 (.bound 0 : Term 1) rfl] reading num0_sat_l
    exact empty a aq
  · intro P Q pu qv qd pq
    obtain_dep ⟨_,S,ps,as'⟩ := (ff P).mp pu
    obtain_dep ⟨T,_,qt⟩ := map.inject.1.2.2 Q qv
    have st : M.MemberSubset S T := by
      transferₛ from pq via map.delta using [ps,qt] reading Formula.satisfies_subset_iff
    exact (ff Q).mpr ⟨qd,T,qt,st a as'⟩
  · intro P Q pv pd _ diff
    exact (Classical.em (M.mem P U)).imp_right fun no =>
      (ed_diff_l Z map ff cl dv pv (fun _ h => h) pd diff).mpr ⟨top,no⟩

omit map in
theoremₛ Es_family_d.filter_l (sp : Ep_space_d d n D) (fn : Fn0_d n ζ a)
    (fam : Es_family_d I π d ζ S F) (au : Rd_entry_d a U F) : Ed_filter_d I π a D U := by
  obtain_dep ⟨_,m,E,g,h,cut⟩ := (fam.2.2 a U).mp au
  obtain rfl := fn.domain_eq_l Z.1 g
  exact Z.1.eq_of_same_members E D (fun x => (h x).trans (sp x).symm) ▸ cut

omit map in
theoremₛ Es_family_d.trace_l (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
    (V : M.Domain) : Eg_trace_d ω d ζ V π F := by
  intro n nw a inj x _
  obtain_dep ⟨D,space⟩ := ZF.exists_functionSpace Z I n d
  have sp : Ep_space_d d n D := fun s => (space s).trans ⟨fn0_of_function_l k,fn0_function_l k⟩
  have sub : M.MemberSubset x D ↔ Eg_arity_d d n x := ⟨fun h s sx => (sp s).mp (h _ sx),
    fun h s sx => (sp s).mpr (h _ sx)⟩
  obtain_dep ⟨U,au⟩ := (fam.2.1 a).mp ((seq a).mpr ⟨n,nw,fn0_function_l k inj.1⟩)
  have read := fam.filter_l Z sp inj.1 au
  refine Iff.trans ?_ ((read x).trans (and_congr sub Iff.rfl))
  exact ⟨fun ⟨Q,aq,xq⟩ => fam.1.2 a Q U aq au ▸ xq,fun xu => ⟨U,au,xu⟩⟩

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d V)
    (dz : Rd_entry_d d ζ π) (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
include hw src dz seq fam

theoremₛ Es_family_d.measures_l : Em_source_d ω d ζ V F := by
  refine ⟨fun n a nw fn => (fam.2.1 a).mp ((seq a).mpr ⟨n,nw,fn0_function_l k fn⟩),fam.1.2,?_⟩
  intro a U au
  obtain_dep ⟨n,nw,fn⟩ := (seq a).mp (((fam.2.2 a U).mp au).1)
  obtain_dep ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw map dz nw
  have f := fn0_of_function_l k fn
  exact ⟨n,D,nw,f,sp,(fam.filter_l Z sp f au).source_l Z map src.closed dd ((sp' a).mpr f)⟩

end YesMetaZFC.SetTheory.LargeCardinal
