import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringTheorem

/-! # 核心模型在奇异基数处正确计算后继

若 K 中的正则序数不低于背景的奇异基数 μ，它的外部共尾度必须严格大于 μ。
否则用 μ 以下的一次正则覆盖就能在 K 内取得一个过短的共尾集。
对 μ 和它在 K 中的后继分别应用，得到奇异性及后继正确性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ ν : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ dj_singular_uncountable_l (hw : M.IsOmega ω) (sing : M.IsSingularCardinal I μ) :
    M.mem ω μ := by
  obtain_dep ⟨a,am,cf⟩ := sing.2
  have lim := (cf.isRegularCardinal Z I).isLimitOrdinal
  exact ordinal_down_l k (hw.isOrdinal k) sing.1.1 (ra_limit_omega_l Z hw lim) am

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
variable (no : ¬ Im_measurable_d Z)
include hw no

theoremₛ dj_regular_high_l {a : D.Domain} (sing : M.IsSingularCardinal I μ)
    (le : M.MemberSubset μ a.val) (reg : D.IsRegularCardinal J a)
    (cf : M.IsCofinality I ν a.val) : M.mem μ ν := by
  have wm := dj_singular_uncountable_l Z hw sing
  rcases KP.ordinal_trichotomy_l k sing.1.1 cf.isCardinal.1 with eq | lt | gt
  · exact (sing.not_regular (eq.symm ▸ cf.isRegularCardinal Z I)).elim
  · exact lt
  obtain_dep ⟨r,rm,wr,rr,nr⟩ := ZFC.regular_below_l I C hw sing.1 wm sing.not_regular gt
  obtain_dep ⟨f,seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨X,ran,_⟩ := seq.isLimit.2.2
  have co := seq.range_isCofinalSubset Z.1 ran
  have sz := ZF.range_size_l I Z rr.isCardinal.1
    (ZF.exists_inclusionInjection Z I (rr.isCardinal.1.transitive ν nr)) seq.isSetFunctionFromTo ran
  have cov := dj_regular_cover_l C hw wr rr no co.1.1 co.2.1 sz
  obtain_dep ⟨Y,cy,xy,ya,_,yr⟩ := cov.shrink_l Z hw a.property co.2.1
  have big : ¬ M.CardinalLessOrEqual I μ Y := by
    rintro ⟨_,f⟩
    exact ZF.cardinal_not_le_member_l I Z sing.1 rm (ZF.exists_compositionInjection Z I f yr)
  obtain_dep ⟨b,bm,small⟩ := cy.small_card_l C hw sing.1.1 big
  let t : D.Domain := ⟨b,dj_core_ordinal_l Z _ (sing.1.1.mem bm)⟩
  let y : D.Domain := ⟨Y,cy⟩
  have sub : D.MemberSubset y a := fun z zy => ya z.val zy
  obtain_dep ⟨v,va,bound⟩ := (ZF.small_subset_bounded_l J W reg sub (show D.mem t a from le b bm)
    (dj_small_core_l Z hw (a := y) (d := t) small)).exists_bound
  obtain_dep ⟨x,xx,vx⟩ := (co.2.2 v.val).mp va
  let u : D.Domain := ⟨x,cy.transitive_l Z (xy x xx)⟩
  rcases bound u (xy _ xx) with eq | uv
  · exact (KP.mem_irrefl_d k v.val (congrArg Subtype.val eq ▸ vx)).elim
  · exact (KP.mem_irrefl_d l v ((reg.isCardinal.1.mem va).transitive u uv v vx)).elim

theoremₛ dj_core_singular_l {a} (sing : M.IsSingularCardinal I a.val) :
    D.IsSingularCardinal J a := by
  have im := dj_core_inner_l Z ω
  have ca := KP.kp_cardinal_reflect_l l k e im.inj im.full (a := a) sing.1
  obtain_dep ⟨ν,nv,cf⟩ := sing.2
  have lim := (KP.kp_limit_image_l l k e im.inj im.full (a := a)).mpr
    (show M.IsLimitOrdinal a.val from cf.hasCofinalSequence.elim fun _ s => s.isLimitOrdinal)
  obtain_dep ⟨m,c⟩ := ZF.cofinality_exists_l J W lim
  refine ⟨ca,m,?_,c⟩
  rcases c.minimal (lim.hasCofinalOrdinalSequence_self W J) with eq | lt
  · have reg : D.IsRegularCardinal J a := eq ▸ c
    have av := dj_regular_high_l C hw no sing (fun _ h => h) reg cf
    exact (KP.mem_irrefl_d k a.val (sing.1.1.transitive ν nv a.val av)).elim
  · exact lt

/-- 用背景后继作参数，可直接在 K 内调用 Hartogs 数的运算接口。 -/
theoremₛ dj_singular_successor_l {a t : D.Domain} (sing : M.IsSingularCardinal I a.val)
    (next : M.IsHartogsNumber I t.val a.val) : D.IsHartogsNumber J t a := by
  have im := dj_core_inner_l Z ω
  have ca := KP.kp_cardinal_reflect_l l k e im.inj im.full (a := a) sing.1
  have wm : D.mem o a := show M.mem ω a.val from dj_singular_uncountable_l Z hw sing
  have inf : D.IsInfiniteCardinal J o a := ⟨ca,ZF.exists_inclusionInjection W J (ca.1.transitive o wm)⟩
  obtain_dep ⟨b,nb⟩ := ZF.exists_hartogsNumber W J a
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) inf nb
  have ot := (KP.kp_ord_image_l l k e im.inj im.full (a := t)).mpr next.1
  rcases KP.ordinal_trichotomy_l l nb.1 ot with eq | lt | gt
  · exact eq ▸ nb
  · have lim := (KP.kp_limit_image_l l k e im.inj im.full).mp reg.isLimitOrdinal
    obtain_dep ⟨v,cf⟩ := ZF.cofinality_exists_l I Z lim
    have ab := (nb.2 a ca.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
    have av := dj_regular_high_l C hw no sing
      (KP.kp_sub_image_l (M := D) (N := M) e im.full (nb.1.transitive a ab)) reg cf
    obtain_dep ⟨_,ba⟩ := (next.2 b.val lim.1).mp lt
    obtain_dep ⟨f,s⟩ := cf.hasCofinalSequence
    exact (ZF.cardinal_not_le_member_l I Z cf.isCardinal av
      (ZF.exists_compositionInjection Z I (s.isSetInjectionFromTo Z I) ba)).elim
  · obtain_dep ⟨_,inj⟩ := (nb.2 t ot).mp gt
    exact (next.not_cardinalLessOrEqual k ⟨_,KP.kp_injection_image_l l k e im.inj im.full inj⟩).elim

end YesMetaZFC.SetTheory.InnerModel
