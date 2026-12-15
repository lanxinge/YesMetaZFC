import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity
import YesMetaZFC.SetTheory.FunctionSpaceAlgebra
import YesMetaZFC.Tactic.Witness.Let
/-!
# 基数指数
本层证明函数集定义的基数指数与代表元选择无关，并导出指数律、单调性与零一律。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure.IsCardinalExponentiation

/-- 由两个同基数代表元得到等势。 -/
private theorem rep_equinumerous {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {κ a b : ℳ.Domain} (ha : ℳ.IsCardinalOf 𝕀 κ a) (hb : ℳ.IsCardinalOf 𝕀 κ b) :
    ℳ.Equinumerous 𝕀 a b :=
  (ha.2.symm hZF 𝕀).trans hZF 𝕀 hb.2

/-- 由两端空间的等势直接关闭基数幂的相等性。 -/
private theorem eq_of_space_equinumerous {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {p q sp sq : ℳ.Domain} (hp : ℳ.IsCardinalOf 𝕀 p sp) (hq : ℳ.IsCardinalOf 𝕀 q sq)
    (heq : ℳ.Equinumerous 𝕀 sp sq) : p = q :=
  hp.1.eq_of_equinumerous hZF 𝕀 hq.1 ((hp.2.trans hZF 𝕀 heq).trans hZF 𝕀 (hq.2.symm hZF 𝕀))

/-- 将规范函数空间传到对应基数幂的代表元集合。 -/
private theorem equinumerous_powerSet {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {κb κe p bs es sp ps : ℳ.Domain}
    (hb : ℳ.IsCardinalOf 𝕀 κb bs) (he : ℳ.IsCardinalOf 𝕀 κe es)
    (hsp : ℳ.IsFunctionSpace 𝕀 sp es bs)
    (hp : ℳ.IsCardinalExponentiation 𝕀 p κb κe)
    (hps : ℳ.IsCardinalOf 𝕀 p ps) :
    ℳ.Equinumerous 𝕀 sp ps := by
  obtain_dep ⟨b', e', sp', hb', he', hsp', hp'⟩ := hp
  have h1 := ZF.equinumerous_functionSpace hZF 𝕀 hsp hsp'
    (rep_equinumerous hZF 𝕀 he he') (rep_equinumerous hZF 𝕀 hb hb')
  exact h1.trans hZF 𝕀 (rep_equinumerous hZF 𝕀 hp' hps)

/-- 沿等势关系前推非空性。 -/
private theorem nonempty_of_equinumerous {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} {𝕀 : 𝒞.Interpretation ℳ}
    {a b : ℳ.Domain} (h : ℳ.Equinumerous 𝕀 a b) (ha : ∃ x, ℳ.mem x a) :
    ∃ y, ℳ.mem y b := by
  obtain_dep ⟨f, hf⟩ := h
  obtain_dep ⟨x, hx⟩ := ha
  obtain_dep ⟨y, hy, _⟩ := hf.1.1.2.2 x hx
  exact ⟨y, hy⟩

/-- 三段单射复合图的逐点读法恢复整体单射。 -/
private theorem comp3_inj {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} {𝕀 : 𝒞.Interpretation ℳ}
    {A B C D f g h F : ℳ.Domain}
    (hf : ℳ.IsSetInjectionFromTo 𝕀 f A B)
    (hg : ℳ.IsSetInjectionFromTo 𝕀 g B C)
    (hh : ℳ.IsSetInjectionFromTo 𝕀 h C D)
    (hF : ℳ.IsSetFunctionFromTo 𝕀 F A D)
    (eF : ∀ a d, ℳ.PairMember 𝕀 a d F ↔
      ℳ.mem a A ∧ ∃ b, ℳ.PairMember 𝕀 a b f ∧ ∃ c, ℳ.PairMember 𝕀 b c g ∧ ℳ.PairMember 𝕀 c d h) :
    ℳ.IsSetInjectionFromTo 𝕀 F A D := by
  refine ⟨hF, fun a₁ a₂ d h₁ h₂ => ?_⟩
  obtain_dep ⟨_, b₁, ab₁, c₁, bc₁, cd₁⟩ := (eF a₁ d).mp h₁
  obtain_dep ⟨_, b₂, ab₂, c₂, bc₂, cd₂⟩ := (eF a₂ d).mp h₂
  obtain rfl := hh.2 c₁ c₂ d cd₁ cd₂
  obtain rfl := hg.2 b₁ b₂ c₁ bc₁ bc₂
  exact hf.2 a₁ a₂ b₁ ab₁ ab₂

/-- 固定底数和指数基数时，基数指数的结果唯一。 -/
theoremₛ eq {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {first second base exponent : ℳ.Domain} (hFirst :
      ℳ.IsCardinalExponentiation 𝕀 first base exponent) (hSecond :
      ℳ.IsCardinalExponentiation 𝕀 second base exponent) :
    first = second := by
  obtain_dep ⟨b₁, e₁, s₁, hb₁, he₁, hs₁, h₁⟩ := hFirst
  obtain_dep ⟨b₂, e₂, s₂, hb₂, he₂, hs₂, h₂⟩ := hSecond
  exact eq_of_space_equinumerous hZF 𝕀 h₁ h₂ <|
    ZF.equinumerous_functionSpace hZF 𝕀 hs₁ hs₂
      (rep_equinumerous hZF 𝕀 he₁ he₂) (rep_equinumerous hZF 𝕀 hb₁ hb₂)

/-- `(3.5)`：乘积底数的幂等于两个幂的乘积。 -/
theoremₛ multiplicative_base .. (hZF)
    {𝒞} (𝕀)
    {firstBase secondBase baseProduct exponent leftPower firstPower secondPower rightPower} (hBaseProduct :
      ℳ.IsCardinalMultiplication 𝕀
        baseProduct firstBase secondBase) (hLeftPower :
      ℳ.IsCardinalExponentiation 𝕀
        leftPower baseProduct exponent) (hFirstPower :
      ℳ.IsCardinalExponentiation 𝕀
        firstPower firstBase exponent) (hSecondPower :
      ℳ.IsCardinalExponentiation 𝕀
        secondPower secondBase exponent) (hRightPower :
      ℳ.IsCardinalMultiplication 𝕀
        rightPower firstPower secondPower) :
    leftPower = rightPower := by
  obtain_dep ⟨bs₁, bs₂, bpSet, hbs₁, hbs₂, hbpSet, hbp⟩ := hBaseProduct
  obtain_dep ⟨lbSet, es, lSp, hlbSet, hes, hlSp, hlCard⟩ := hLeftPower
  obtain_dep ⟨pSet₁, pSet₂, rProd, hpSet₁, hpSet₂, hrProd, hrCard⟩ := hRightPower
  letₛ normL := ⟪es ⟶ bpSet⟫ using 𝕀
  letₛ normR := ⟪(es ⟶ bs₁ as norm₁) × (es ⟶ bs₂ as norm₂)⟫ using 𝕀
  have hL := ZF.equinumerous_functionSpace hZF 𝕀 hlSp hnormL
    (Structure.Equinumerous.refl hZF 𝕀 es) (rep_equinumerous hZF 𝕀 hlbSet hbp)
  have hSplit := ZF.equinumerous_functionSpaceIntoProduct hZF 𝕀
    hnormL hnorm₁ hnorm₂ hnormR hbpSet
  obtain_dep ⟨m₁, hm₁⟩ := equinumerous_powerSet hZF 𝕀 hbs₁ hes hnorm₁ hFirstPower hpSet₁
  obtain_dep ⟨m₂, hm₂⟩ := equinumerous_powerSet hZF 𝕀 hbs₂ hes hnorm₂ hSecondPower hpSet₂
  have hR := ZF.equinumerous_cartesianProduct hZF 𝕀 hnormR hrProd hm₁ hm₂
  exact eq_of_space_equinumerous hZF 𝕀 hlCard hrCard <|
    (hL.trans hZF 𝕀 hSplit).trans hZF 𝕀 hR

/-- `(3.6)`：指数上的基数加法转化为两个幂的乘法。 -/
theoremₛ additive_exponent .. (hZF)
    {𝒞} (𝕀)
    {base firstExponent secondExponent exponentSum leftPower firstPower secondPower rightPower} (hExponentSum :
      ℳ.IsCardinalAddition 𝕀
        exponentSum firstExponent secondExponent) (hLeftPower :
      ℳ.IsCardinalExponentiation 𝕀
        leftPower base exponentSum) (hFirstPower :
      ℳ.IsCardinalExponentiation 𝕀
        firstPower base firstExponent) (hSecondPower :
      ℳ.IsCardinalExponentiation 𝕀
        secondPower base secondExponent) (hRightPower) :
    leftPower = rightPower := by
  obtain_dep ⟨es₁, es₂, eUnion, hes₁, hes₂, hDisj, heUnion, heSum⟩ := hExponentSum
  obtain_dep ⟨bSet, esSum, lSp, hbSet, hesSum, hlSp, hlCard⟩ := hLeftPower
  obtain_dep ⟨pSet₁, pSet₂, rProd, hpSet₁, hpSet₂, hrProd, hrCard⟩ := hRightPower
  letₛ normL := ⟪eUnion ⟶ bSet⟫ using 𝕀
  letₛ normR := ⟪(es₁ ⟶ bSet as norm₁) × (es₂ ⟶ bSet as norm₂)⟫ using 𝕀
  have hL := ZF.equinumerous_functionSpace hZF 𝕀 hlSp hnormL
    (rep_equinumerous hZF 𝕀 hesSum heSum) (Structure.Equinumerous.refl hZF 𝕀 bSet)
  have hSplit := ZF.equinumerous_functionSpaceOverUnion hZF 𝕀
    hnormL hnorm₁ hnorm₂ hnormR heUnion hDisj
  obtain_dep ⟨m₁, hm₁⟩ := equinumerous_powerSet hZF 𝕀 hbSet hes₁ hnorm₁ hFirstPower hpSet₁
  obtain_dep ⟨m₂, hm₂⟩ := equinumerous_powerSet hZF 𝕀 hbSet hes₂ hnorm₂ hSecondPower hpSet₂
  have hR := ZF.equinumerous_cartesianProduct hZF 𝕀 hnormR hrProd hm₁ hm₂
  exact eq_of_space_equinumerous hZF 𝕀 hlCard hrCard <|
    (hL.trans hZF 𝕀 hSplit).trans hZF 𝕀 hR

/-- `(3.7)`：幂的幂等于以指数乘积为指数的幂。 -/
theoremₛ iterated_exponent .. (hZF)
    {𝒞} (𝕀)
    {base firstExponent secondExponent innerPower leftPower exponentProduct rightPower} (hInnerPower :
      ℳ.IsCardinalExponentiation 𝕀
        innerPower base firstExponent) (hLeftPower :
      ℳ.IsCardinalExponentiation 𝕀
        leftPower innerPower secondExponent) (hExponentProduct :
      ℳ.IsCardinalMultiplication 𝕀
        exponentProduct firstExponent secondExponent) (hRightPower :
      ℳ.IsCardinalExponentiation 𝕀
        rightPower base exponentProduct) :
    leftPower = rightPower := by
  obtain_dep ⟨bSet, es₁, inSp, hbSet, hes₁, hinSp, hinCard⟩ := hInnerPower
  obtain_dep ⟨lbSet, es₂, lSp, hlbSet, hes₂, hlSp, hlCard⟩ := hLeftPower
  obtain_dep ⟨es₁', es₂', epSet, hes₁', hes₂', hepSet, hepCard⟩ := hExponentProduct
  obtain_dep ⟨rbSet, rExp, rSp, hrbSet, hrExp, hrSp, hrCard⟩ := hRightPower
  letₛ normL := ⟪es₂ ⟶ inSp⟫ using 𝕀
  letₛ normR := ⟪(es₁ × es₂ as normP) ⟶ bSet⟫ using 𝕀
  have hL := ZF.equinumerous_functionSpace hZF 𝕀 hlSp hnormL
    (Structure.Equinumerous.refl hZF 𝕀 es₂) (rep_equinumerous hZF 𝕀 hlbSet hinCard)
  have hCurry := ZF.equinumerous_nestedFunctionSpace hZF 𝕀 hinSp hnormL hnormP hnormR
  obtain_dep ⟨m₁, hm₁⟩ := rep_equinumerous hZF 𝕀 hes₁ hes₁'
  obtain_dep ⟨m₂, hm₂⟩ := rep_equinumerous hZF 𝕀 hes₂ hes₂'
  have hP := ZF.equinumerous_cartesianProduct hZF 𝕀 hnormP hepSet hm₁ hm₂
  have hR := ZF.equinumerous_functionSpace hZF 𝕀 hnormR hrSp
    (hP.trans hZF 𝕀 (rep_equinumerous hZF 𝕀 hepCard hrExp)) (rep_equinumerous hZF 𝕀 hbSet hrbSet)
  exact eq_of_space_equinumerous hZF 𝕀 hlCard hrCard <|
    (hL.trans hZF 𝕀 hCurry).trans hZF 𝕀 hR

/-- `(3.8)`：固定指数时，基数指数关于底数单调。 -/
theoremₛ monotone_base .. (hZF)
    {𝒞} (𝕀)
    {firstPower secondPower firstBase secondBase exponent} (hBase :
      ℳ.CardinalLessOrEqual 𝕀 firstBase secondBase) (hFirst :
      ℳ.IsCardinalExponentiation 𝕀
        firstPower firstBase exponent) (hSecond :
      ℳ.IsCardinalExponentiation 𝕀
        secondPower secondBase exponent) :
    ℳ.CardinalLessOrEqual 𝕀 firstPower secondPower := by
  obtain_dep ⟨bs₁, es₁, sp₁, hbs₁, hes₁, hsp₁, hp₁⟩ := hFirst
  obtain_dep ⟨bs₂, es₂, sp₂, hbs₂, hes₂, hsp₂, hp₂⟩ := hSecond
  obtain_dep ⟨domMap, hDom⟩ := rep_equinumerous hZF 𝕀 hes₁ hes₂
  obtain_dep ⟨f₁, hf₁⟩ := hbs₁.2.symm hZF 𝕀
  obtain_dep ⟨bi, hbi⟩ := hBase
  obtain_dep ⟨f₂, hf₂⟩ := hbs₂.2
  letₛ baseMap := ⟪f₂ ∘ bi ∘ f₁⟫ using 𝕀 via hf₁.1.1, hbi.1, hf₂.1.1
  have hBaseInj := comp3_inj hf₁.1 hbi hf₂.1 hbaseMap ebaseMap
  obtain_dep ⟨spInj, hSpInj⟩ := ZF.exists_functionSpaceTransportInjection hZF 𝕀 hsp₁ hsp₂ hDom hBaseInj
  obtain_dep ⟨p₁, hpMap₁⟩ := hp₁.2
  obtain_dep ⟨p₂, hpMap₂⟩ := hp₂.2.symm hZF 𝕀
  letₛ toSecond := ⟪p₂ ∘ spInj ∘ p₁⟫ using 𝕀 via hpMap₁.1.1, hSpInj.1, hpMap₂.1.1
  exact ⟨toSecond, comp3_inj hpMap₁.1 hSpInj hpMap₂.1 htoSecond etoSecond⟩

/-- `(3.9)`：非空的较小指数不大于较大指数时，基数指数保持单调。 -/
theoremₛ monotone_exponent_of_nonempty .. (hZF)
    {𝒞} (𝕀)
    {firstPower secondPower base firstExponent secondExponent} (hFirstExponentNonempty :
      ∃ value, ℳ.mem value firstExponent) (hExponent :
      ℳ.CardinalLessOrEqual 𝕀 firstExponent secondExponent) (hFirst :
      ℳ.IsCardinalExponentiation 𝕀
        firstPower base firstExponent) (hSecond :
      ℳ.IsCardinalExponentiation 𝕀
        secondPower base secondExponent) :
    ℳ.CardinalLessOrEqual 𝕀 firstPower secondPower := by
  obtain_dep ⟨bs₁, es₁, sp₁, hbs₁, hes₁, hsp₁, hp₁⟩ := hFirst
  obtain_dep ⟨bs₂, es₂, sp₂, hbs₂, hes₂, hsp₂, hp₂⟩ := hSecond
  have hes₁Nonempty := nonempty_of_equinumerous hes₁.2 hFirstExponentNonempty
  obtain_dep ⟨f₁, hf₁⟩ := hes₁.2.symm hZF 𝕀
  obtain_dep ⟨ei, hei⟩ := hExponent
  obtain_dep ⟨f₂, hf₂⟩ := hes₂.2
  letₛ domMap := ⟪f₂ ∘ ei ∘ f₁⟫ using 𝕀 via hf₁.1.1, hei.1, hf₂.1.1
  have hDomInj := comp3_inj hf₁.1 hei hf₂.1 hdomMap edomMap
  obtain_dep ⟨baseMap, hBaseMap⟩ := rep_equinumerous hZF 𝕀 hbs₁ hbs₂
  have hSpaceInjection : ∃ map, ℳ.IsSetInjectionFromTo 𝕀 map sp₁ sp₂ := by
    classical
    by_cases hNonempty : ∃ value, ℳ.mem value bs₂
    · obtain_dep ⟨d, hd⟩ := hNonempty
      exact ZF.exists_functionSpaceExtensionInjection hZF 𝕀 hsp₁ hsp₂ hDomInj hBaseMap.1 hd
    · have hEmpty : ∀ f, ¬ ℳ.mem f sp₁ := fun f hf => by
        obtain_dep ⟨x, hx⟩ := hes₁Nonempty
        obtain_dep ⟨y, hy, _⟩ := ((hsp₁ f).mp hf).2.2 x hx
        exact hNonempty (nonempty_of_equinumerous ⟨baseMap, hBaseMap⟩ ⟨y, hy⟩)
      have hSub : ℳ.MemberSubset sp₁ sp₂ := fun f hf => (hEmpty f hf).elim
      letₛ map := ⟪sp₁ ↪ sp₂⟫ using 𝕀 via hSub
      exact ⟨map, hmap⟩
  obtain_dep ⟨spInj, hSpInj⟩ := hSpaceInjection
  obtain_dep ⟨p₁, hpMap₁⟩ := hp₁.2
  obtain_dep ⟨p₂, hpMap₂⟩ := hp₂.2.symm hZF 𝕀
  letₛ toSecond := ⟪p₂ ∘ spInj ∘ p₁⟫ using 𝕀 via hpMap₁.1.1, hSpInj.1, hpMap₂.1.1
  exact ⟨toSecond, comp3_inj hpMap₁.1 hSpInj hpMap₂.1 htoSecond etoSecond⟩

/-- `(3.10)`：任意基数的零次幂等于一。 -/
theoremₛ zero_exponent .. (hZF)
    {𝒞} (𝕀)
    {power base zero one zeroSet oneSet oneValue} (hZero : ℳ.IsCardinalOf 𝕀 zero zeroSet) (hZeroSet : ∀ value, ¬ ℳ.mem value zeroSet)
    (hOne : ℳ.IsCardinalOf 𝕀 one oneSet) (hOneSet : ℳ.IsSingletonOf oneSet oneValue) (hPower :
      ℳ.IsCardinalExponentiation 𝕀 power base zero) :
    power = one := by
  obtain_dep ⟨_, es, sp, _, he, hsp, hRes⟩ := hPower
  have hesEmpty : ∀ x, ¬ ℳ.mem x es := fun x hx =>
    let ⟨_, hy⟩ := nonempty_of_equinumerous (rep_equinumerous hZF 𝕀 he hZero) ⟨x, hx⟩
    hZeroSet _ hy
  exact eq_of_space_equinumerous hZF 𝕀 hRes hOne <|
    ZF.equinumerous_functionSpaceFromEmpty hZF 𝕀 hsp hesEmpty hOneSet

/-- `(3.10)`：一的任意基数次幂仍等于一。 -/
theoremₛ one_base .. (hZF)
    {𝒞} (𝕀)
    {power exponent one oneSet oneValue} (hOne hOneSet) (hPower :
      ℳ.IsCardinalExponentiation 𝕀 power one exponent) :
    power = one := by
  obtain_dep ⟨bs, es, sp, hb, _, hsp, hRes⟩ := hPower
  letₛ normSp := ⟪es ⟶ oneSet⟫ using 𝕀
  have h1 := ZF.equinumerous_functionSpace hZF 𝕀 hsp hnormSp
    (Structure.Equinumerous.refl hZF 𝕀 es) (rep_equinumerous hZF 𝕀 hb hOne)
  have h2 := ZF.equinumerous_functionSpaceIntoSingleton hZF 𝕀 hnormSp hOneSet
  exact eq_of_space_equinumerous hZF 𝕀 hRes hOne (h1.trans hZF 𝕀 h2)

/-- `(3.10)`：非空指数下，零的基数次幂等于零。 -/
theoremₛ zero_base_of_nonempty_exponent .. (hZF)
    {𝒞} (𝕀)
    {power exponent zero zeroSet} (hExponentNonempty : ∃ value, ℳ.mem value exponent) (hZero hZeroSet) (hPower :
      ℳ.IsCardinalExponentiation 𝕀 power zero exponent) :
    power = zero := by
  obtain_dep ⟨bs, es, sp, hb, he, hsp, hRes⟩ := hPower
  have hesNonempty := nonempty_of_equinumerous he.2 hExponentNonempty
  letₛ normSp := ⟪es ⟶ zeroSet⟫ using 𝕀
  have h1 := ZF.equinumerous_functionSpace hZF 𝕀 hsp hnormSp
    (Structure.Equinumerous.refl hZF 𝕀 es) (rep_equinumerous hZF 𝕀 hb hZero)
  have h2 := ZF.equinumerous_functionSpaceIntoEmpty_of_nonempty hZF 𝕀 hnormSp hesNonempty hZeroSet
  exact eq_of_space_equinumerous hZF 𝕀 hRes hZero (h1.trans hZF 𝕀 h2)

end Structure.IsCardinalExponentiation
end SetTheory
end YesMetaZFC
