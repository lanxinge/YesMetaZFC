import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringFamily
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! # 沿奇异基数分块

以单射把 X 排进 μ，再按真初段截取。每一块都可以使用一个严格较小的
不可数正则基数作界，且不同的块可以用不同的界。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω μ ν a X f : M.Domain} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 非正则的不可数基数以下有任意高的不可数正则基数。 -/
theoremₛ ZFC.regular_below_l (C : M.Models ZFC) (hw : M.IsOmega ω)
    (cm : M.IsCardinal I μ) (wm : M.mem ω μ) (sing : ¬ M.IsRegularCardinal I μ)
    (am : M.mem a μ) : ∃ r, M.mem r μ ∧ M.mem ω r ∧ M.IsRegularCardinal I r ∧ M.mem a r := by
  let Z := ZFC.models_zf_l C
  obtain_dep ⟨v,vm,inf,av,_⟩ := ZF.common_cardinal_l I Z cm.1 wm am wm
  obtain_dep ⟨r,hr⟩ := ZF.exists_hartogsNumber Z I v
  have reg := ZFC.hartogs_regular_l I C hw inf hr
  refine ⟨r,?_,(hr.2 ω (hw.isOrdinal (ZF.modelsKP Z))).mpr inf.2,reg,(hr.2 a (cm.1.mem am)).mpr av⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hr.1 cm.1 with eq | lt | gt
  · exact (sing (eq ▸ reg)).elim
  · exact lt
  · exact (ZF.cardinal_not_le_member_l I Z cm vm ((hr.2 μ cm.1).mp gt)).elim

theoremₛ ZF.short_cofinal_l (Z : M.Models ZF) (cm : M.IsCardinal I μ) (lim : M.IsLimitOrdinal μ)
    (sing : ¬ M.IsRegularCardinal I μ) :
    ∃ a D, M.mem a μ ∧ M.IsCofinalSubset D μ ∧ M.CardinalLessOrEqual I D a := by
  obtain_dep ⟨a,cf⟩ := ZF.cofinality_exists_l I Z lim
  obtain_dep ⟨g,cg⟩ := cf.hasCofinalSequence
  have size : M.CardinalLessOrEqual I a μ := ⟨g,cg.isSetInjectionFromTo Z I⟩
  have am := (cf.isCardinal.eq_or_mem_of_cardinalLessOrEqual Z I cm size).resolve_left
    (fun e => sing (show M.IsCofinality I μ μ from e ▸ cf))
  obtain_dep ⟨D,ran,_⟩ := cg.isLimit.2.2
  exact ⟨a,D,am,cg.range_isCofinalSubset Z.1 ran,
    ZF.range_size_l I Z cf.isCardinal.1 (ZF.exists_inclusionInjection Z I (fun _ h => h))
      cg.isSetFunctionFromTo ran⟩

namespace InnerModel
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "J" => kp_pair_l k

theoremₛ dj_piece_l (inj : M.IsSetInjectionFromTo J f X μ) (a : M.Domain) :
    ∃ B, M.MemberSubset B X ∧ M.CardinalLessOrEqual J B a ∧
      ∀ x i, Rd_entry_d x i f → M.mem i a → M.mem x B := by
  obtainₛ B,cut := ⟪x ∈ X | ∃ i ∈ a, rd_entry0_sat_l(x,i,f)⟫
  have sub : M.MemberSubset B X := fun _ h => ((cut _).mp h).1
  obtainₛ p,part := ⟪f ↾ B⟫ using J
  have fn := part.isSetFunctionFromTo inj.1 sub
  refine ⟨B,sub,⟨p,⟨fn.1,fn.2.1,?_⟩,fun x y i xi yi =>
    inj.2 x y i ((part.2 x i).mp xi).2 ((part.2 y i).mp yi).2⟩,?_⟩
  · intro x xb
    obtain_dep ⟨_,i,ia,xi⟩ := (cut x).mp xb
    exact ⟨i,ia,(part.2 _ _).mpr ⟨xb,xi⟩⟩
  · exact fun x i xi ia => (cut _).mpr ⟨inj.1.input_mem_of_pairMember xi,i,ia,xi⟩

theoremₛ Dj_small_d.enlarge_l {k : M.Models KP} (h : Dj_small_d k ω ν X)
    (le : M.MemberSubset ν μ) : Dj_small_d k ω μ X := by
  obtain_dep ⟨cx,g,cg,inj⟩ := h
  exact ⟨cx,g,cg,inj.1.mono_target_l (kp_pair_l k) le,inj.2⟩

end InnerModel
end YesMetaZFC.SetTheory
