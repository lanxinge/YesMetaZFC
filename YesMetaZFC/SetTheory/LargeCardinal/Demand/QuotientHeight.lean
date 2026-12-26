import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalQuotient
import YesMetaZFC.SetTheory.Card.PowerFunction
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.DependentChoice
open scoped YesMetaZFC.Tactic.Slim

/-! # 小支撑上的不可达序数商

常值函数给出下界。任一代表的值域有界，它的前驱可在大集外截短，
于是全体前驱由一个严格较小的集合覆盖。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ qh_graphs_l {ω D θ μ a B} (hw : M.IsOmega ω) (above : M.mem ω θ)
    (strong : M.IsStrongLimitCardinal I θ) (small : M.CardinalLessOrEqual I D μ) (mt : M.mem μ θ)
    (at' : M.mem a θ) (space : M.IsFunctionSpace I B D a) :
    ∃ b, M.mem b θ ∧ M.CardinalLessOrEqual I B b := by
  obtain ⟨ν,vt,inf,⟨g,hg⟩,av⟩ := ZF.common_cardinal_l I Z strong.1.1 above mt at'
  letₛ P := ⟪D × a⟫ using I
  letₛ Q := ⟪𝒫(P)⟫
  obtain ⟨f,hf⟩ := small
  have pv := ZF.infinite_product_l I Z hw inf (ZF.exists_compositionInjection Z I hf hg) av hP
  obtain ⟨b,hb,q,qi⟩ := ZF.strong_power_bound_l I Z strong vt pv hQ
  have sub : M.MemberSubset B Q := fun v hv => (hQ v).mpr fun p hp =>
    (hP p).mpr ((fn0_of_function_l k ((space v).mp hv)).1 p hp)
  obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection Z I sub
  exact ⟨b,hb,ZF.exists_compositionInjection Z I hi qi⟩

theoremₛ Rq_ordinal_quotient_d.lower_l {D θ U G δ q}
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (h : Rq_ordinal_quotient_d Z D θ U G δ q) :
    M.CardinalLessOrEqual I θ δ := by
  obtainₛ (point) f,fn,read := ⟪a ∈ θ ↦ b ∈ δ |
    ∃ g ∈ G, Rd_entry_d(g,b,q) ∧ ∀ i ∈ D, Rd_entry_d(i,a,g)⟫ using I
  case value =>
    intro a ha
    obtain ⟨g,fg,ex⟩ := ZF.exists_constantFunction Z I (source := D) ha
    have gg := (h.space g).mpr fg
    obtain ⟨b,hb,gb⟩ := h.function.2.2 g gg
    refine ⟨b,hb,⟨g,gg,gb,fun i hi => (ex _ _).mpr ⟨hi,rfl⟩⟩,?_⟩
    rintro c ⟨t,ht,tc,all⟩
    have eq := (fn0_of_function_l k fg).ext_l Z.1 (fn0_of_function_l k ((h.space t).mp ht))
      fun i hi => ⟨a,(ex i a).mpr ⟨hi,rfl⟩,all i hi⟩
    exact h.function.1.2 g b c gb (eq.symm ▸ tc)
  refine ⟨f,fn,?_⟩
  intro a b c ac bc
  obtain ⟨_,g,hg,gc,ga⟩ := (read a c).mp ac
  obtain ⟨_,t,ht,tc,tb⟩ := (read b c).mp bc
  obtain ⟨A,au,agree⟩ := (h.read g t c c gc tc).1.mp rfl
  obtain ⟨i,ia⟩ := ultra.2.1 A au
  have hi := ultra.1.1 A au i ia
  obtain ⟨v,_,ig,it⟩ := agree i ia
  exact (((h.space g).mp hg).1.2 i a v (ga i hi) ig).trans (((h.space t).mp ht).1.2 i v b it (tb i hi))

theoremₛ Rq_ordinal_quotient_d.height_l (CM : M.Models ZFC) {ω D θ U G δ q μ}
    (hw : M.IsOmega ω) (above : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (strong : M.IsStrongLimitCardinal I θ)
    (small : M.CardinalLessOrEqual I D μ) (mt : M.mem μ θ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (h : Rq_ordinal_quotient_d Z D θ U G δ q) :
    δ = θ := by
  rcases KP.ordinal_trichotomy_l k h.ordinal strong.1.1 with eq | lt | gt
  · exact eq
  · exact (ZF.cardinal_not_le_member_l I Z strong.1 lt (h.lower_l Z ultra)).elim
  obtain ⟨f,hf,ft⟩ := h.onto θ gt
  obtain ⟨a,ha,clip⟩ := ZF.ord_range_bound_l I Z reg mt small ((h.space f).mp hf)
  letₛ B := ⟪D ⟶ a⟫ using I
  obtain ⟨b,hb,j,ji⟩ := qh_graphs_l Z hw above strong small mt ha hB
  letₛ C := ⟪θ ∪ B⟫
  obtainₛ R,rel,read := ⟪α, g ∈ C | Rd_entry_d(g,α,q)⟫ using I
  have exists' α (at' : M.mem α θ) : ∃ g, M.mem g B ∧ Rd_entry_d α g R := by
    obtain ⟨t,ht,ta⟩ := h.onto α (h.ordinal.transitive _ gt _ at')
    have tt := (h.space t).mp ht
    obtain ⟨A,au,less⟩ := (h.read t f α θ ta ft).2.mp at'
    obtainₛ (point) g,fg,law := ⟪i ∈ D ↦ x ∈ a | (i ∈ A ∧ Rd_entry_d(i,x,t)) ∨
      (i ∉ A ∧ Rd_entry_d(i,x,f))⟫ using I
    case value =>
      intro i hi
      by_cases ia : M.mem i A
      · obtain ⟨x,_,y,_,ix,iy,xy⟩ := less i ia
        exact ⟨x,(strong.1.1.mem ha).transitive _ (clip.output_mem_of_pairMember iy) _ xy,Or.inl ⟨ia,ix⟩,
          fun v hv => hv.elim (fun z => tt.1.2 _ _ _ ix z.2) fun z => (z.1 ia).elim⟩
      · have ff := (h.space f).mp hf
        obtain ⟨x,_,ix⟩ := ff.2.2 i hi
        exact ⟨x,clip.output_mem_of_pairMember ix,Or.inr ⟨ia,ix⟩,fun v hv =>
          hv.elim (fun z => (ia z.1).elim) fun z => ff.1.2 _ _ _ ix z.2⟩
    have gf := (h.space g).mpr (fg.mono_target_l I (strong.1.1.transitive _ ha))
    obtain ⟨u,_,gu⟩ := h.function.2.2 g gf
    have eq : u = α := (h.read g t u α gu ta).1.mpr ⟨A,au,fun i ia => by
      have hi := ultra.1.1 A au i ia
      obtain ⟨x,hx,ix⟩ := tt.2.2 i hi
      exact ⟨x,hx,(law i x).mpr ⟨hi,Or.inl ⟨ia,ix⟩⟩,ix⟩⟩
    have gb := (hB g).mpr fg
    exact ⟨g,gb,(read α g).mpr ⟨(hC α).mpr (Or.inl at'),(hC g).mpr (Or.inr gb),eq ▸ gu⟩⟩
  obtain ⟨p,fp,choose⟩ := ZFC.uniformize_l I CM exists'
  have inj : M.IsSetInjectionFromTo I p θ B := ⟨fp,fun α β t a b =>
    h.function.1.2 _ _ _ ((read _ _).mp (choose α t a)).2.2 ((read _ _).mp (choose β t b)).2.2⟩
  exact (ZF.cardinal_not_le_member_l I Z strong.1 hb (ZF.exists_compositionInjection Z I inj ji)).elim

end YesMetaZFC.SetTheory.LargeCardinal
