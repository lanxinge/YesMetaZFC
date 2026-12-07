import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # 名字求值的秩界

在扩张内同时握有地面名字的秩表和实际求值表。反例名字用基础公理取极小元，
其所有接受条目已满足秩界，故该名字本身也满足秩界。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u

section Syntax
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Nv_bad_d / nv_bad_m (D F s) in M using I :=
  ⟪∃ v α β, rd_entry0_sat_l(s,v,D) ∧ rd_entry0_sat_l(s,α,F) ∧ rk_sat_l(v,β) ∧ ¬ β ⊆ α⟫

end Syntax

variable {M : Structure.{u}}

/-- 单个低秩名称的原有支撑可截到包含该名称的传递秩层。 -/
theorem np_small_support_l (hZF : M.Models ZF) {m V B t : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) m V) (limit : M.IsLimitOrdinal m)
    (ht : M.mem t V) (name : Name_d M B t) :
    ∃ S, M.mem S V ∧ M.mem t S ∧ Supp_d M B S := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨α,A,hα,rankA,sub⟩ := (ZF.v_unfold_l I hZF rank t).mp ht
  obtain_dep ⟨β,hβ,ab⟩ := limit.2.2 α hα
  obtain_dep ⟨X,rankX⟩ := ZF.v_exists_l I hZF (limit.1.mem hβ)
  have htX := (ZF.v_unfold_l I hZF rankX t).mpr ⟨α,A,ab,rankA,sub⟩
  have hX := ZF.v_mem_l I hZF rankX rank hβ
  have tr := v_transitive_l I rankX
  obtain_dep ⟨S,htS,supp⟩ := name
  let φ : UnarySchema 1 := { code := .mem 0 1 }
  let ρ : Env M 1 := ⟨fun _ => S, fun _ => S⟩
  obtain_dep ⟨W,sep⟩ := ZF.separation_exists_d hZF φ ρ X
  have read a : M.mem a W ↔ M.mem a X ∧ M.mem a S := sep a
  refine ⟨W,v_subset_mem_l I rank hX (fun a ha => ((read a).mp ha).1),
    (read t).mpr ⟨htX,htS⟩,?_⟩
  intro a ha p hp
  obtain_dep ⟨haX,haS⟩ := (read a).mp ha
  obtain_dep ⟨s,b,pair,sS,bB⟩ := supp a haS p hp
  obtain_dep ⟨v,vp,sv⟩ := (kpair_union_l M pair s).mpr (Or.inl rfl)
  exact ⟨s,b,pair,(read s).mpr ⟨tr v (tr p (tr a haX p hp) v vp) s sv,sS⟩,bB⟩

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任何名字的实际取值留在同一旧序数给出的秩界内。 -/
theorem name_value_rank_l {δ X B R z b : M.Domain} (rank : V_d I δ X) (O : Cond_order_d M B R z)
    {G : M.Domain → Prop} (g : Generic_d M B R z G) (gb : G b)
    (e : M.Domain → (extension_l M Z B R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {Y : (extension_l M Z B R z G).Domain}
    (rY : V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e δ) Y)
    {t : M.Domain} (tX : M.mem t X) {x : (extension_l M Z B R z G).Domain}
    (tx : Qval_d M B R z G t x) : (extension_l M Z B R z G).mem x Y := by
  classical
  let E := extension_l M Z B R z G
  let ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨S,tS,supp⟩ := qval_name_l tx
  obtain_dep ⟨A,F,fn,rf⟩ := name_rank_graph_l Z S
  obtain_dep ⟨D,_,dv⟩ := support_values_l Z O g (g.proper b gb).1 supp e ec
  have entries := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZE.1
  have old {α : M.Domain} (oa : M.IsOrdinal α) : E.IsOrdinal (e α) :=
    image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z g) oa
  have rankRead s a (edge : Entry_d E (e s) a (e F)) : ∃ α, Rk_d I s α ∧ e α = a := by
    obtain_dep ⟨r,α,ra,rs,eq⟩ := (image_entries_l e ef fn.1.1 (e s) a).mp edge
    have h := ei rs
    subst r
    exact ⟨α,((rf s α).mp ra).2,eq⟩
  let ρ : Env E 2 := ⟨Fin.cases (e F) (fun _ => D),fun _ => D⟩
  let φ : UnarySchema 2 := {code := closedₛ (nv_bad_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest)}
  have sat s : φ.denote ρ s ↔ Nv_bad_d J D (e F) s := readₛ nv_bad_sat_l J ZE.1 ..
  obtain_dep ⟨K,sep⟩ := ZF.separation_exists_d ZE φ ρ (e S)
  have bad s := (sep s).trans (and_congr_right fun _ => sat s)
  have empty : ∀ s, ¬ E.mem s K := by
    intro s sk
    obtain_dep ⟨a,aK,least⟩ := entry_min_l ZE ⟨s,sk⟩
    obtain_dep ⟨_,v,α,β,av,aα,rv,nb⟩ := (bad a).mp aK
    obtain_dep ⟨u,uS,rfl,uv⟩ := (dv a v).mp av
    obtain ⟨γ,ru,rfl⟩ := rankRead u α aα
    obtain_dep ⟨V,rV⟩ := ZF.v_exists_l J ZE (old ru.ordinal)
    obtain_dep ⟨_,_,_,minimum⟩ := rv
    apply nb (minimum (e γ) V rV ?_)
    intro y hy
    obtain_dep ⟨s,p,sp,_,sy⟩ := (qval_mem_l O Z g uv).mp hy
    have sS : M.mem s S := by
      obtain_dep ⟨a,ab,au⟩ := sp
      obtain_dep ⟨v,q,vp,vs,_⟩ := supp u uS a au
      exact (kpair_injective_l M vp ab).1 ▸ vs
    obtain ⟨ξ,rs⟩ := ZF.rk_exists_l I Z s
    obtain ⟨η,ry⟩ := ZF.rk_exists_l J ZE y
    have eξγ := (image_member_l e ei ef).mpr (name_rank_drop_l Z rs ru sp)
    have small : E.MemberSubset η (e ξ) := by
      apply Classical.byContradiction
      intro no
      exact least (e s) (e p) ((entries s p u).mp sp) ((bad (e s)).mpr
        ⟨(image_member_l e ei ef).mpr sS,y,e ξ,η,(dv _ _).mpr ⟨s,sS,rfl,sy⟩,
          (entries s ξ F).mp ((rf s ξ).mpr ⟨sS,rs⟩),ry,no⟩)
    apply (ZF.rk_mem_l J ZE ry rV).mpr
    rcases ordinal_subset_cases_l (ZF.modelsKP ZE) ry.ordinal (old rs.ordinal) small with eq | lt
    · exact eq.symm ▸ eξγ
    · exact (old ru.ordinal).transitive (e ξ) eξγ η lt
  obtain ⟨α,rt⟩ := ZF.rk_exists_l I Z t
  obtain ⟨β,rx⟩ := ZF.rk_exists_l J ZE x
  have small : E.MemberSubset β (e α) := by
    apply Classical.byContradiction
    intro no
    exact empty (e t) ((bad (e t)).mpr ⟨(image_member_l e ei ef).mpr tS,x,e α,β,
      (dv _ _).mpr ⟨t,tS,rfl,tx⟩,(entries t α F).mp ((rf t α).mpr ⟨tS,rt⟩),rx,no⟩)
  have aδ := (image_member_l e ei ef).mpr ((ZF.rk_mem_l I Z rt rank).mp tX)
  apply (ZF.rk_mem_l J ZE rx rY).mpr
  rcases ordinal_subset_cases_l (ZF.modelsKP ZE) rx.ordinal (old rt.ordinal) small with eq | lt
  · exact eq.symm ▸ aδ
  · exact (v_ordinal_l J rY).transitive (e α) aδ β lt

end YesMetaZFC.Model.Forcing.Internal
