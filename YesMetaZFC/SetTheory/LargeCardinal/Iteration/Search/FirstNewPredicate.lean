import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCode

/-! # 最小化共同段以后的首项新谓词
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {Y S j γ P i x y a b δ V t h H D F q η Q T U W : M.Domain}
variable {N K C : M.Domain}

variable (k₀ : M.Models KP) in
/-- 在第 η 次后继扩张中有谓词元素落在共同段之外。 -/
private set_predicate Itv_gain_d / itv_gain_m (P C η) in M using k₀,k₀.1 :=
  ⟪∃ V W x, InnerModel.ja_value_sat_l(P,η,V) ∧ InnerModel.ja_step_sat_l(P,V,W) ∧
    x ∈ W ∧ x ∈ P ∧ x ∉ C⟫

/-- 第一次出现新谓词元素的前一层。它同时按原谓词和共同截面生成，
在壳和末模型内是同一个集合。 -/
structure Itv_first_d (P γ Y δ C D N b η V W x : M.Domain) : Prop where
  after : M.MemberSubset δ η
  early : M.mem η b
  below : M.mem η γ
  old : M.MemberSubset C V
  inside : M.mem V N
  visible : M.mem V Y
  level : InnerModel.Ja_value_d P η V
  passive : InnerModel.Ja_value_d D η V
  trace : Ra_cut_d P V D
  step : InnerModel.Ja_step_d P V W
  sub : M.MemberSubset W Y
  fresh : M.mem x W ∧ M.mem x P ∧ ¬ M.mem x V

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
/-- 同时在反例高度与末端高度之下最小化。前一层的每个对象都在更早
的某次后继扩张中出现，因此最小性足以确定这一整层的谓词截面。 -/
theoremₛ itv_first_new_l (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (dn : M.mem D N) (bn : M.mem b N) (ob : M.IsOrdinal b)
    (od : M.IsOrdinal δ) (lc : InnerModel.Ja_value_d P δ C) (cut : Ra_cut_d P C D)
    (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (ag : M.MemberSubset a γ) (ab : M.MemberSubset a b) (lu : InnerModel.Ja_value_d P a U)
    (xu : M.mem x U) (xp : M.mem x P) (xc : ¬ M.mem x C) :
    ∃ η V W y, Itv_first_d P γ Y δ C D N b η V W y := by
  haveₛ⟨i,ia,T,lt,H,step,xh⟩ := (ja_value_equation_l K lu x).mp xu
  obtainₛ F,read := ⟪j ∈ γ | j ∈ b ∧ Itv_gain_d(P,C,j)⟫
  haveₛ⟨η,ef,min⟩ := KP.mem_minimal_exists_d k (set := F)
    ⟨i,(read _).mpr ⟨ag _ ia,ab _ ia,T,H,x,lt,step,xh,xp,xc⟩⟩
  haveₛ⟨eg,eb,V,W,y,lv,sw,yw,yp,yc⟩ := (read _).mp ef
  have oe := og.mem eg
  have de : M.MemberSubset δ η := by
    rcases KP.ordinal_trichotomy_l k od oe with eq | h | h
    · exact eq ▸ fun _ q => q
    · exact oe.transitive _ h
    exact (yc ((ja_value_equation_l K lc y).mpr ⟨η,h,V,lv,W,sw,yw⟩)).elim
  have cv := ja_value_mono_l K de lc lv
  have old t (tv : M.mem t V) (tp : M.mem t P) : M.mem t C := by
    apply Classical.byContradiction
    intro tc
    haveₛ⟨j,je,S,ls,Q,sq,tq⟩ := (ja_value_equation_l K lv t).mp tv
    exact min j ((read _).mpr ⟨og.transitive _ eg _ je,ob.transitive _ eb _ je,S,Q,t,ls,sq,tq,tp,tc⟩) je
  have cap : Ra_cut_d P V D :=
    ⟨fun t h => ⟨cv _ (cut.1 t h).1,(cut.1 t h).2⟩,fun t tv tp => cut.2 _ (old _ tv tp) tp⟩
  have ld := ja_value_trace_l K oe lv cap
  exact ⟨η,V,W,y,de,eb,eg,cv,rt_ja_value_mem_l Z tr ne l dn (tr _ bn _ eb) ld,
    ja_value_mem_l K eg lv ly,lv,ld,cap,sw,fun t tw => (ja_value_equation_l K ly t).mpr
      ⟨η,eg,V,lv,W,sw,tw⟩,yw,yp,fun t => yc (old y t yp)⟩

end YesMetaZFC.SetTheory.LargeCardinal
