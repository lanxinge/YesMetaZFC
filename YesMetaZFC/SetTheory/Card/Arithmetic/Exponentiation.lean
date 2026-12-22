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
private theoremₛ rep_equinumerous {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {κ a b : ℳ.Domain} (ha : ℳ.IsCardinalOf 𝕀 κ a) (hb : ℳ.IsCardinalOf 𝕀 κ b) :
    ℳ.Equinumerous 𝕀 a b :=
  (ha.2.symm hZF 𝕀).trans hZF 𝕀 hb.2

/-- 由两端空间的等势直接关闭基数幂的相等性。 -/
private theoremₛ eq_of_space_equinumerous .. (hZF)
    {𝒞} (𝕀)
    {p q sp sq} (hp : ℳ.IsCardinalOf 𝕀 p sp) (hq : ℳ.IsCardinalOf 𝕀 q sq)
    (heq : ℳ.Equinumerous 𝕀 sp sq) : p = q :=
  hp.1.eq_of_equinumerous hZF 𝕀 hq.1 ((hp.2.trans hZF 𝕀 heq).trans hZF 𝕀 (hq.2.symm hZF 𝕀))

/-- 将规范函数空间传到对应基数幂的代表元集合。 -/
private theoremₛ equinumerous_powerSet .. (hZF)
    {𝒞} (𝕀)
    {κb κe p bs es sp ps}
    (hb : ℳ.IsCardinalOf 𝕀 κb bs) (he : ℳ.IsCardinalOf 𝕀 κe es)
    (hsp : ℳ.IsFunctionSpace 𝕀 sp es bs)
    (hp : ℳ.IsCardinalExponentiation 𝕀 p κb κe)
    (hps : ℳ.IsCardinalOf 𝕀 p ps) :
    ℳ.Equinumerous 𝕀 sp ps := by
  obtain_dep ⟨b', e', sp', hb', he', hsp', hp'⟩ := hp
  haveₛ h1 := ZF.equinumerous_functionSpace via [rep_equinumerous hZF 𝕀 he he', rep_equinumerous hZF 𝕀 hb hb']
  balance [h1.trans, rep_equinumerous]

/-- 沿等势关系前推非空性。 -/
private theorem nonempty_of_equinumerous {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} {𝕀 : 𝒞.Interpretation ℳ}
    {a b : ℳ.Domain} (h : ℳ.Equinumerous 𝕀 a b) (ha : ∃ x, ℳ.mem x a) :
    ∃ y, ℳ.mem y b := by
  obtainₛ f from h
  chaseₛ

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
    ℳ.IsSetInjectionFromTo 𝕀 F A D := by chaseₛ

/-- 固定底数和指数基数时，基数指数的结果唯一。 -/
theoremₛ eq .. (hZF)
    {𝒞} (𝕀)
    {first second base exponent} (hFirst :
      ℳ.IsCardinalExponentiation 𝕀 first base exponent) (hSecond :
      ℳ.IsCardinalExponentiation 𝕀 second base exponent) :
    first = second := by
  obtain_dep ⟨b₁, e₁, s₁, hb₁, he₁, hs₁, h₁⟩ := hFirst
  obtain_dep ⟨b₂, e₂, s₂, hb₂, he₂, hs₂, h₂⟩ := hSecond
  exact eq_of_space_equinumerous hZF 𝕀 h₁ h₂ <|
    (fillₛ ZF.equinumerous_functionSpace via [rep_equinumerous hZF 𝕀 he₁ he₂, rep_equinumerous hZF 𝕀 hb₁ hb₂])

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
  haveₛ hL := ZF.equinumerous_functionSpace via [Structure.Equinumerous.refl hZF 𝕀 es, rep_equinumerous hZF 𝕀 hlbSet hbp]
  haveₛ hSplit := ZF.equinumerous_functionSpaceIntoProduct via []
  obtainₛ m₁ from fillₛ equinumerous_powerSet via [hbs₁]
  obtainₛ m₂ from fillₛ equinumerous_powerSet via [hbs₂]
  haveₛ hR := ZF.equinumerous_cartesianProduct via []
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
  haveₛ hL := ZF.equinumerous_functionSpace via
    [rep_equinumerous hZF 𝕀 hesSum heSum, Structure.Equinumerous.refl hZF 𝕀 bSet]
  haveₛ hSplit := ZF.equinumerous_functionSpaceOverUnion via []
  obtainₛ m₁ from fillₛ equinumerous_powerSet via [hnorm₁]
  obtainₛ m₂ from fillₛ equinumerous_powerSet via [hnorm₂]
  haveₛ hR := ZF.equinumerous_cartesianProduct via []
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
  haveₛ hL := ZF.equinumerous_functionSpace via
    [Structure.Equinumerous.refl hZF 𝕀 es₂, rep_equinumerous hZF 𝕀 hlbSet hinCard]
  haveₛ hCurry := ZF.equinumerous_nestedFunctionSpace via []
  obtainₛ m₁ from rep_equinumerous hZF 𝕀 hes₁ hes₁'
  obtainₛ m₂ from rep_equinumerous hZF 𝕀 hes₂ hes₂'
  haveₛ hP := ZF.equinumerous_cartesianProduct via []
  haveₛ hR := ZF.equinumerous_functionSpace via
    [hP.trans hZF 𝕀 (rep_equinumerous hZF 𝕀 hepCard hrExp), rep_equinumerous hZF 𝕀 hbSet hrbSet]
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
  obtainₛ f₁ from hbs₁.2.symm hZF 𝕀
  obtainₛ bi from hBase
  obtainₛ f₂ from hbs₂.2
  letₛ baseMap := ⟪f₂ ∘ bi ∘ f₁⟫ using 𝕀
  haveₛ hBaseInj := comp3_inj via [hf₁.1, hf₂.1]
  obtain_dep ⟨spInj, hSpInj⟩ := fillₛ ZF.exists_functionSpaceTransportInjection via []
  obtain_dep ⟨p₁, hpMap₁⟩ := hp₁.2
  obtain_dep ⟨p₂, hpMap₂⟩ := hp₂.2.symm hZF 𝕀
  letₛ toSecond := ⟪p₂ ∘ spInj ∘ p₁⟫ using 𝕀
  exact ⟨toSecond, (fillₛ comp3_inj via [hpMap₁.1, hpMap₂.1])⟩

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
  obtainₛ f₁ from hes₁.2.symm hZF 𝕀
  obtainₛ ei from hExponent
  obtainₛ f₂ from hes₂.2
  letₛ domMap := ⟪f₂ ∘ ei ∘ f₁⟫ using 𝕀
  haveₛ hDomInj := comp3_inj via [hf₁.1, hf₂.1]
  obtain_dep ⟨baseMap, hBaseMap⟩ := rep_equinumerous hZF 𝕀 hbs₁ hbs₂
  have hSpaceInjection : ∃ map, ℳ.IsSetInjectionFromTo 𝕀 map sp₁ sp₂ := by
    classical
    by_cases hNonempty : ∃ value, ℳ.mem value bs₂
    · obtainₛ d from hNonempty
      balance [ZF.exists_functionSpaceExtensionInjection, hBaseMap.1]
    · have hEmpty : ∀ f, ¬ ℳ.mem f sp₁ := fun f hf => by
        obtainₛ x from hes₁Nonempty
        chaseₛ [((hsp₁ f).mp hf)] at x as ⟨y, hy, _⟩
        exact hNonempty (nonempty_of_equinumerous ⟨baseMap, hBaseMap⟩ ⟨y, hy⟩)
      have hSub : ℳ.MemberSubset sp₁ sp₂ := fun f hf => (hEmpty f hf).elim
      letₛ map := ⟪sp₁ ↪ sp₂⟫ using 𝕀
      balance via []
  obtain_dep ⟨spInj, hSpInj⟩ := hSpaceInjection
  obtain_dep ⟨p₁, hpMap₁⟩ := hp₁.2
  obtain_dep ⟨p₂, hpMap₂⟩ := hp₂.2.symm hZF 𝕀
  letₛ toSecond := ⟪p₂ ∘ spInj ∘ p₁⟫ using 𝕀
  exact ⟨toSecond, (fillₛ comp3_inj via [hpMap₁.1, hpMap₂.1])⟩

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
    (fillₛ ZF.equinumerous_functionSpaceFromEmpty via [])

/-- `(3.10)`：一的任意基数次幂仍等于一。 -/
theoremₛ one_base .. (hZF)
    {𝒞} (𝕀)
    {power exponent one oneSet oneValue} (hOne hOneSet) (hPower :
      ℳ.IsCardinalExponentiation 𝕀 power one exponent) :
    power = one := by
  obtain_dep ⟨bs, es, sp, hb, _, hsp, hRes⟩ := hPower
  letₛ normSp := ⟪es ⟶ oneSet⟫ using 𝕀
  haveₛ h1 := ZF.equinumerous_functionSpace via [Structure.Equinumerous.refl hZF 𝕀 es, rep_equinumerous hZF 𝕀 hb hOne]
  balance [eq_of_space_equinumerous, ZF.equinumerous_functionSpaceIntoSingleton, h1.trans]

/-- `(3.10)`：非空指数下，零的基数次幂等于零。 -/
theoremₛ zero_base_of_nonempty_exponent .. (hZF)
    {𝒞} (𝕀)
    {power exponent zero zeroSet} (hExponentNonempty : ∃ value, ℳ.mem value exponent) (hZero hZeroSet) (hPower :
      ℳ.IsCardinalExponentiation 𝕀 power zero exponent) :
    power = zero := by
  obtain_dep ⟨bs, es, sp, hb, he, hsp, hRes⟩ := hPower
  have hesNonempty := nonempty_of_equinumerous he.2 hExponentNonempty
  letₛ normSp := ⟪es ⟶ zeroSet⟫ using 𝕀
  haveₛ h1 := ZF.equinumerous_functionSpace via [Structure.Equinumerous.refl hZF 𝕀 es, rep_equinumerous hZF 𝕀 hb hZero]
  balance [eq_of_space_equinumerous, ZF.equinumerous_functionSpaceIntoEmpty_of_nonempty, h1.trans]

end Structure.IsCardinalExponentiation
end SetTheory
end YesMetaZFC
