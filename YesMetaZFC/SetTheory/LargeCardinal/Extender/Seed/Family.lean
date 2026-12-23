import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Measure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportEmbedding

/-! # 从单种子正集构造任意长度的支撑测度族
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e S j d P i x y a b r V n t h H F p u v w : M.Domain}
variable {m B s T U W K ℓ : M.Domain}

/-- 全局赋值仅在指定支撑的值域上要求递增。支撑本身允许重复和重排。 -/
set_predicate Eo_on_d / eo_on_m (d ℓ H a e) in M :=
  ⟪Fn0_d(ℓ,d,e) ∧ ∀ i x u, rd_entry0_sat_l(i,x,a) → rd_entry0_sat_l(x,u,e) →
    u ∈ H ∧ ∀ j y v, rd_entry0_sat_l(j,y,a) → rd_entry0_sat_l(y,v,e) → x ∈ y → u ∈ v⟫

set_predicate Eo_pos_d / eo_pos_m (d ℓ U n a P) in M :=
  ⟪∃ H ∈ U, ∀ e, Eo_on_d(d,ℓ,H,a,e) → ∀ t, Cp0_d(n,ℓ,d,a,e,t) → t ∈ P⟫

/-- 对同一个正集，只取源已有的测试。 -/
set_predicate Eo_column_d / eo_column_m (d ℓ X U n a V) in M :=
  ⟪∀ P, P ∈ V ↔ P ∈ X ∧ Eg_arity_d(d,n,P) ∧ Eo_pos_d(d,ℓ,U,n,a,P)⟫

theoremₛ Eo_on_d.mono_l (p : Eo_on_d d ℓ H a e) (ht : M.MemberSubset H T) :
    Eo_on_d d ℓ T a e :=
  ⟨p.1,fun i x u ix xu => ⟨ht _ (p.2 i x u ix xu).1,(p.2 i x u ix xu).2⟩⟩

theoremₛ Eo_on_d.restrict_l (p : Eo_on_d d ℓ H a e)
    (sub : ∀ i x, Rd_entry_d i x b → ∃ j, Rd_entry_d j x a) : Eo_on_d d ℓ H b e := by
  refine ⟨p.1,?_⟩
  intro i x u ix xu
  haveₛ⟨r,rx⟩ := sub _ _ ix
  refine ⟨(p.2 _ _ _ rx xu).1,?_⟩
  intro j y v jy yv
  haveₛ⟨s,sy⟩ := sub _ _ jy
  exact (p.2 _ _ _ rx xu).2 _ _ _ sy yv

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z in
/-- 按支撑逐列取幂集中的唯一解。不使用全背景幂集上的超滤。 -/
theoremₛ eo_family_l (hw : M.IsOmega ω) (d ℓ X U : M.Domain) :
    ∃ F, M.IsSetFunction I F ∧ (∀ n a, M.mem n ω → Fn0_d n ℓ a → ∃ V, Rd_entry_d a V F) ∧
      ∀ a V, Rd_entry_d a V F → ∃ n, M.mem n ω ∧ Fn0_d n ℓ a ∧ Eo_column_d d ℓ X U n a V := by
  haveₛ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw ℓ
  letₛ B := ⟪𝒫(X)⟫
  obtainₛ F,fn,read := ⟪a ∈ S ↦ V ∈ B | ∃ n ∈ ω, Fn0_d(n,ℓ,a) ∧ Eo_column_d(d,ℓ,X,U,n,a,V)⟫ using I
  case total =>
    intro a h
    haveₛ⟨n,nw,fa⟩ := (space _).mp h
    obtainₛ V,cut := ⟪P ∈ X | Eg_arity_d(d,n,P) ∧ Eo_pos_d(d,ℓ,U,n,a,P)⟫
    exact ⟨V,n,nw,fn0_of_function_l k fa,cut⟩
  case unique =>
    rintro a _ V W ⟨n,_,fa,v⟩ ⟨m,_,ga,w⟩
    obtain rfl := fa.domain_eq_l Z.1 ga
    exact Z.1.eq_of_same_members _ _ fun P => (v P).trans (w P).symm
  case bound =>
    rintro a V _ ⟨_,_,_,v⟩
    exact (hB V).mpr fun P h => ((v P).mp h).1
  exact ⟨F,fn.1,fun n a nw fa => (fn.2.1 a).mp ((space a).mpr ⟨n,nw,fn0_function_l k fa⟩),
    fun _ _ h => ((read _ _).mp h).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
