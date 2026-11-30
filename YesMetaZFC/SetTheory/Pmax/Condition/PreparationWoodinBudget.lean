import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullBudget
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinRow

/-! # 共同预算与原名称阵列的 Woodin 强窗 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel LargeCardinal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (J : kpair_convention_l.Interpretation M)

private set_predicate Co_joint_budget_d / co_joint_budget_m (F₀ F₂ F₃ ν ξ ζ) in M
    using J, (Extensional M) :=
  ⟪Formula.satisfies_isRegularCardinal_iff(ζ) ∧ Formula.satisfies_isStrongLimitCardinal_iff(ζ) ∧
    ν ∈ ζ ∧ ξ ∈ ζ ∧
    (∀ y, (Formula.satisfies_orderedPairMem_iff(ξ,y,F₀) ∨
      Formula.satisfies_orderedPairMem_iff(ξ,y,F₂) ∨ Formula.satisfies_orderedPairMem_iff(ξ,y,F₃)) → y ∈ ζ)⟫

end

/-- 地面函数逐点同时界住三类实际预算和指定起点。 -/
private theorem co_joint_budget_l {ω η F₀ F₂ F₃ ν : M.Domain}
    (hw : M.IsOmega ω) (wd : Woodin_d I η) (νη : M.mem ν η)
    (f₀ : M.IsSetFunctionFromTo I F₀ η η) (f₂ : M.IsSetFunctionFromTo I F₂ η η)
    (f₃ : M.IsSetFunctionFromTo I F₃ η η) :
    ∃ F, M.IsSetFunctionFromTo I F η η ∧
      ∀ ξ ζ, M.PairMember I ξ ζ F → Co_joint_budget_d I F₀ F₂ F₃ ν ξ ζ := by
  have rη : M.IsRegularCardinal I η := by
    obtain ⟨_,_,_,_,r,_,_,_⟩ := wd
    exact r
  have ord := rη.isCardinal.1
  have upper {a b : M.Domain} (aη : M.mem a η) (bη : M.mem b η) :
      ∃ c, M.mem c η ∧ (a = c ∨ M.mem a c) ∧ (b = c ∨ M.mem b c) := by
    rcases ord.wellOrder.linear.compare a aη b bη with same | ab | ba
    · exact ⟨b,bη,.inl (Z.1.eq_of_same_members a b same),.inl rfl⟩
    · exact ⟨b,bη,.inr ab,.inl rfl⟩
    · exact ⟨a,aη,.inl rfl,.inr ba⟩
  let ρ : Env M 4 := ⟨Fin.cases F₀ (Fin.cases F₂ (Fin.cases F₃ (fun _ => ν))),fun _ => ν⟩
  let φ : BinarySchema 4 := {
    code := closedₛ co_joint_budget_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have sat ξ ζ : φ.denote ρ ξ ζ ↔ Co_joint_budget_d I F₀ F₂ F₃ ν ξ ζ :=
    readₛ co_joint_budget_sat_l I Z.1 ((ρ.push ξ).push ζ) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
  obtain ⟨F,fn,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := η) (Y := η) (fun ξ ξη => by
    obtain ⟨a,aη,ea⟩ := f₀.2.2 ξ ξη
    obtain ⟨b,bη,eb⟩ := f₂.2.2 ξ ξη
    obtain ⟨c,cη,ec⟩ := f₃.2.2 ξ ξη
    obtain ⟨u,uη,νu,ξu⟩ := upper νη ξη
    obtain ⟨v,vη,av,bv⟩ := upper aη bη
    obtain ⟨t,tη,ut,vt⟩ := upper uη vη
    obtain ⟨s,sη,ts,cs⟩ := upper tη cη
    obtain ⟨ζ,sζ,ζη,_,reg,strong⟩ := woodin_inaccessible_above_l I CM hw wd sη
    have oζ := reg.isCardinal.1
    have down {a b} (hb : M.mem b ζ) (h : a = b ∨ M.mem a b) : M.mem a ζ :=
      h.elim (fun e => e.symm ▸ hb) (oζ.transitive b hb a)
    have tζ := down sζ ts
    have uζ := down tζ ut
    have vζ := down tζ vt
    refine ⟨ζ,ζη,(sat ξ ζ).mpr ⟨reg,strong,down uζ νu,down uζ ξu,?_⟩⟩
    rintro y (ey | ey | ey)
    · exact f₀.1.2 ξ a y ea ey ▸ down vζ av
    · exact f₂.1.2 ξ b y eb ey ▸ down vζ bv
    · exact f₃.1.2 ξ c y ec ey ▸ down sζ cs)
  exact ⟨F,fn,fun ξ ζ e => (sat ξ ζ).mp (read ξ ζ e)⟩

/-- NS3 的共同强窗。临界点同时对三类预算封闭，并保留窗口内原阵列的准确条目。 -/
theorem co_woodin_array_budget_l {ω η X A F₀ F₂ F₃ ν : M.Domain}
    (hw : M.IsOmega ω) (wd : Woodin_d I η) (rank : V_d I η X) (νη : M.mem ν η)
    (f₀ : M.IsSetFunctionFromTo I F₀ η η) (f₂ : M.IsSetFunctionFromTo I F₂ η η)
    (f₃ : M.IsSetFunctionFromTo I F₃ η η) (rows : M.IsSetFunction I A) :
    ∃ δ ζ P, M.mem δ η ∧ M.mem ν δ ∧ M.IsRegularCardinal I δ ∧ M.IsStrongLimitCardinal I δ ∧
      M.mem ζ η ∧ M.IsRegularCardinal I ζ ∧ M.IsStrongLimitCardinal I ζ ∧
      (∀ ξ y, M.mem ξ δ → (M.PairMember I ξ y F₀ ∨ M.PairMember I ξ y F₂ ∨ M.PairMember I ξ y F₃) →
        M.mem y δ) ∧
      (∀ y, (M.PairMember I δ y F₀ ∨ M.PairMember I δ y F₂ ∨ M.PairMember I δ y F₃) → M.mem y ζ) ∧
      (∀ n U β τ z, M.mem n ω → M.PairMember I n U A → M.mem β X → M.mem τ X → KPair_d M z ω n →
        (Wd_budget_d P z β τ ↔ M.PairMember I β τ U)) ∧
      ∀ b, M.mem b η → ∃ L R V N S B i δ', M.mem L η ∧ M.mem δ L ∧ M.mem b L ∧ M.mem ζ L ∧
        M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧ V_d I L V ∧
        Wd_closed_strength_d Z ω δ L X R P V N S B i δ' ∧
        ∀ n U β τ z, M.mem n ω → M.PairMember I n U A → M.mem β V → M.mem τ V → KPair_d M z ω n →
          (Wd_budget_d B z β τ ↔ M.PairMember I β τ U) := by
  obtain ⟨F,fn,read⟩ := co_joint_budget_l CM hw wd νη f₀ f₂ f₃
  obtain ⟨D,code⟩ := ns_array_pred_exists_l Z ω X ω A
  obtain ⟨ω',X',z,P,δ,ζ,hw',rank',empty,_,_,other,δη,eζ,close,windows⟩ := woodin_budget_l CM wd fn D
  have Xeq := ZF.v_unique_l I Z rank' rank
  have weq := Z.1.eq_of_same_members ω' ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 ω' hw'.1 x⟩)
  subst X'
  subst ω'
  have limit : M.IsLimitOrdinal η := by
    obtain ⟨_,_,_,_,r,_,_,_⟩ := wd
    exact r.isLimitOrdinal
  have ζη := fn.output_mem_of_pairMember eζ
  obtain ⟨rζ,sζ,_,_,bound⟩ := read δ ζ eζ
  obtain ⟨L,R,V,N,S,B,i,δ',Lη,δL,_,_,_,_,vL,strong,_⟩ := windows ν νη
  have measure := strong.measurable_l Z hw rank limit δL
  have ωδ := ed_critical_omega_l I Z hw strong.embedding (v_transitive_l I rank) strong.transitive strong.critical
  obtain ⟨o,_,oω⟩ := hw.1.1
  have oδ := strong.critical.ordinal.transitive ω ωδ o oω
  have oη := limit.1.transitive δ δη o oδ
  obtain ⟨a,aη,oa⟩ := fn.2.2 o oη
  have νa := (read o a oa).2.2.1
  have νδ := strong.critical.ordinal.transitive a (close o a oδ oa) ν νa
  refine ⟨δ,ζ,P,δη,νδ,measure.regular_l I Z,measure.strong_limit_l I CM,ζη,rζ,sζ,?_,bound,?_,?_⟩
  · intro ξ y ξδ ey
    obtain ⟨a,_,ξa⟩ := fn.2.2 ξ (limit.1.transitive δ δη ξ ξδ)
    exact strong.critical.ordinal.transitive a (close ξ a ξδ ξa) y ((read ξ a ξa).2.2.2.2 y ey)
  · intro n U β τ t nω nU βX τX ht
    have ωX := (v_transitive_l I rank) δ strong.critical.source ω ωδ
    have tX := wd_pair_mem_l Z rank limit ωX ((v_transitive_l I rank) ω ωX n nω) ht
    obtain ⟨q,hq⟩ := (I).total β τ
    obtain ⟨p,hp⟩ := (I).total t q
    have pX := wd_pair_mem_l Z rank limit tX (wd_pair_mem_l Z rank limit βX τX hq) hp
    have label : ¬ ∃ u, KPair_d M p z u := by
      rintro ⟨u,hu⟩
      have e := (kpair_injective_l M hp hu).1
      obtain ⟨s,_,_,_,hs⟩ := ht
      exact empty s (e ▸ (hs s).mpr (.inl rfl))
    have e : M.mem p P ↔ M.mem p D := (other p label).trans ⟨And.right,fun h => ⟨pX,h⟩⟩
    exact (wd_budget_code_l Z.1 hp hq P).trans (e.trans
      ((wd_budget_code_l Z.1 hp hq D).symm.trans (code.read_l Z rows limit rank nω nU ht tX βX τX)))
  · intro b bη
    obtain ⟨L,R,V,N,S,B,i,δ',Lη,δL,bL,ζL,reg,str,vL,strong,_⟩ := windows b bη
    refine ⟨L,R,V,N,S,B,i,δ',Lη,δL,bL,ζL,reg,str,vL,strong,?_⟩
    intro n U β τ t nω nU βV τV ht
    have ωV := ZF.v_ordinal_mem_l I Z vL (reg.isCardinal.1.transitive δ δL ω ωδ)
    have tV := wd_pair_mem_l Z vL reg.isLimitOrdinal ωV ((v_transitive_l I vL) ω ωV n nω) ht
    have tz : t ≠ z := by
      intro eq
      obtain ⟨s,_,_,_,hs⟩ := ht
      exact empty s (eq ▸ (hs s).mpr (.inl rfl))
    have tr := wd_budget_other_entry_l Z rank Lη vL reg.isLimitOrdinal strong other tz tV βV τV
    have sub := ZF.v_mono_l I Z vL rank (limit.1.transitive L Lη)
    exact tr.trans (code.read_l Z rows limit rank nω nU ht (sub t tV) (sub β βV) (sub τ τV))

/-- 从原坍缩的实际阵列选择同一反射首段。该首段同时得到预稠密截断和地面坏壳见证预算。 -/
theorem co_lcoll_woodin_budget_l {ω κ η X A P Q b c ν : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (wd : Woodin_d I η)
    (rank : V_d I η X) (νη : M.mem ν η) (col : Lcoll_d I ω κ η P Q)
    (empty : ∀ x, ¬ M.mem x b) (check : Check_d M b κ c)
    (array : Ns_nice_array_d I ω κ η X b P Q A) :
    ∃ δ χ ζ W, M.mem δ η ∧ M.mem κ δ ∧ M.mem ν δ ∧
      M.IsRegularCardinal I δ ∧ M.IsStrongLimitCardinal I δ ∧
      M.mem χ ζ ∧ M.mem ζ η ∧
      Co_lcoll_predense_window_d CM ω κ A b δ X ∧
      Co_lcoll_bad_budget_window_d I ω κ A b c δ χ ∧
      ∀ a, M.mem a η → ∃ L R V N S B i δ', M.mem L η ∧ M.mem δ L ∧ M.mem a L ∧ M.mem ζ L ∧
        M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧ V_d I L V ∧
        Wd_closed_strength_d Z ω δ L X R W V N S B i δ' ∧
        ∀ n U U₀ α, M.mem n ω → M.PairMember I n U A → M.mem U₀ X → M.IsRestrictionOf I U₀ U δ →
          M.mem α X → Ns_nice_fam_name_d M b δ U₀ α →
          ∃ U' α', Rd_entry_d U₀ U' i ∧ Rd_entry_d α α' i ∧
            ∀ β τ, M.mem β L → M.mem τ V →
              (M.PairMember I β τ U' ↔ M.PairMember I β τ U) ∧
              (M.PairMember I β τ U → Rd_entry_d τ b α') := by
  obtain ⟨_,rη,_,_,_,κη⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  obtain ⟨σ,ση,kσ,νσ⟩ : ∃ σ, M.mem σ η ∧ (κ = σ ∨ M.mem κ σ) ∧ (ν = σ ∨ M.mem ν σ) := by
    rcases rη.isCardinal.1.wellOrder.linear.compare κ κη ν νη with eq | lt | gt
    · exact ⟨ν,νη,.inl (Z.1.eq_of_same_members κ ν eq),.inl rfl⟩
    · exact ⟨ν,νη,.inr lt,.inl rfl⟩
    · exact ⟨κ,κη,.inl rfl,.inr gt⟩
  obtain ⟨F₀,F₂,F₃,f₀,f₂,f₃,pred,bad⟩ :=
    co_lcoll_bad_budget_l CM hw hκ wd rank col empty check array
  obtain ⟨δ,ζ,W,δη,σδ,rδ,sδ,ζη,_,_,close,bound,read,windows⟩ :=
    co_woodin_array_budget_l CM (A := A) hw wd rank ση f₀ f₂ f₃ array.1
  have down {a} (ha : a = σ ∨ M.mem a σ) : M.mem a δ :=
    ha.elim (fun eq => eq.symm ▸ σδ) (rδ.isCardinal.1.transitive σ σδ a)
  have κδ := down kσ
  obtain ⟨χ,_,eχ⟩ := f₃.2.2 δ δη
  refine ⟨δ,χ,ζ,W,δη,κδ,down νσ,rδ,sδ,bound χ (.inr (.inr eχ)),ζη,?_,bad δ χ eχ κδ,?_⟩
  · exact pred δ κδ δη rδ sδ (fun x y hx h =>
      close x y hx (h.elim Or.inl (fun e => .inr (.inl e))))
  · intro a aη
    obtain ⟨L,R,V,N,S,B,i,δ',Lη,δL,aL,ζL,rL,sL,vL,strong,agree⟩ := windows a aη
    refine ⟨L,R,V,N,S,B,i,δ',Lη,δL,aL,ζL,rL,sL,vL,strong,?_⟩
    intro n U U₀ α nω edge U₀X restriction αX name
    obtain ⟨U',ui,exactRow⟩ := co_woodin_row_image_l Z hw rank rη.isLimitOrdinal vL rL δL strong nω U₀X restriction
      (read n U · · · nω edge) (agree n U · · · nω edge)
    obtain ⟨α',ai,hit⟩ := co_woodin_row_name_l Z hw rank rη.isLimitOrdinal vL rL δL strong empty ui αX name
    exact ⟨U',α',ui,ai,fun β τ βL τV =>
      let e := exactRow β τ βL τV
      ⟨e,fun h => hit β τ βL τV (e.mpr h)⟩⟩

end YesMetaZFC.SetTheory.Pmax
