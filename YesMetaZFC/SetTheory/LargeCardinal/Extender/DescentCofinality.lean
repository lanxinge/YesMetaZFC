import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentEscape
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableBound
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # 单参数生成时，不良基迫使共同后继有可数共尾度

先在 ZF 中从任意给定的下降列取出递增部分枚举，再提取可数共尾集。
只在由关系不良基取下降列时使用 DC。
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
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

theoremₛ Ew_raw_d.coefficients_l (hw : M.IsOmega ω) (raw : Ew_raw_d ω d ζ X X F G R)
    (line : Fn0_d ω G L) :
    ∃ E, M.MemberSubset E X ∧ M.CardinalLessOrEqual I E ω ∧
      ∀ i p n a f, Rd_entry_d i p L → Rd_triple_d p n a f → M.mem f E := by
  obtainₛ (point) T,fn,read := ⟪i ∈ ω ↦ f ∈ X | ∃ p n a, rd_entry0_sat_l(i,p,L) ∧
    rd_triple0_sat_l(p,n,a,f)⟫ using I
  case value =>
    intro i iw
    haveₛ⟨p,pg,ip⟩ := line.2.1 i iw
    haveₛ⟨n,a,f,tag,_,_,fx,_⟩ := (raw.node p).mp pg
    refine ⟨f,fx,⟨p,n,a,ip,tag⟩,?_⟩
    rintro v ⟨q,_,_,iq,code⟩
    obtain rfl := (fn0_function_l k line).1.2 _ _ _ ip iq
    balance [tag.unique_l]
  obtainₛ E,ran := ⟪ranₛ(T)⟫ via fn
  have size : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  exact ⟨E,fun f h => ((ran f).mp h).elim fun _ e => fn.output_mem_of_pairMember e,
    (fillₛ ZF.range_size_l via [hw.isOrdinal k]),fun i p n a f ip tag =>
      (ran f).mpr ⟨i,(read i f).mpr ⟨(line.bound_l ip).1,p,n,a,ip,tag⟩⟩⟩

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
    (raw : Ew_raw_d ω d ζ X X F G R)
include hw ld lb lv ht db num cut raw

/-- 从实际下降列抽出的可数多个代表函数没有共同的层内 d 枚举。
不使用整层的生成性，也不要求支撑界等于临界点的像。 -/
theoremₛ Ew_raw_d.uncovered_l (base : Ew_source_d k ω d ζ V F)
    (low : Ew_raw_d ω d ζ V V F G₀ R') (wf : Wf_rel_d G₀ R')
    (fl : Fn0_d ω G L) (desc : Wf_desc_d R L) :
    ∃ E, M.MemberSubset E X ∧ M.CardinalLessOrEqual I E ω ∧
      ∀ h, M.mem h X → Fn0_d d X h → ¬ ∀ x, M.mem x E → ∃ i, Rd_entry_d i x h := by
  haveₛ⟨E,sub,size,coeff⟩ := raw.coefficients_l Z hw fl
  refine ⟨E,sub,size,fun h hx fn cover => ?_⟩
  haveₛ⟨i,p,ip,miss⟩ := raw.escape_l Z hw ld lb lv ht db num cut base low wf fl desc hx (fn0_function_l k fn).1
  haveₛ⟨n,a,f,tag,_⟩ := (raw.node p).mp (fl.bound_l ip).2
  haveₛ⟨t,tf⟩ := cover f (coeff i p n a f ip tag)
  exact miss ⟨n,a,f,tag,t,(fn.bound_l tf).1,tf⟩

variable (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p)
include map dz seq fam rv gen

theoremₛ Ew_raw_d.descent_cofinal_l (fl : Fn0_d ω G L) (desc : Wf_desc_d R L) :
    M.IsCofinality I ω b := by
  apply Classical.byContradiction
  intro unc
  have agree := cut.agree_l Z hw lb lv ht db num
  haveₛ⟨_,_,_,_,base,low,wf,_⟩ := eg_derived_low_l Z hw lb.1 lv map dz ld.2.1 agree.small seq fam
  haveₛ⟨E,sub,size,miss⟩ := raw.uncovered_l Z hw ld lb lv ht db num cut base low wf fl desc
  haveₛ⟨h,hx,fn,cover⟩ := gen.countable_bound_l via []
  exact miss h hx fn cover

theoremₛ Ew_raw_d.uncountable_l (dc : Dc_d I ω) (unc : ¬ M.IsCofinality I ω b) :
    Wf_rel_d G R :=
  wf_of_no_desc_l Z dc fun _ fl desc =>
    unc (raw.descent_cofinal_l Z hw ld lb lv ht db num cut map dz seq fam rv gen fl desc)

end YesMetaZFC.SetTheory.LargeCardinal
