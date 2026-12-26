import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeSpan
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterPureGeneration

/-! # 从合法输入的单值定义取得统一的低名字
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i y A n h D p v w α β B Q U σ θ K : M.Domain}
variable {l : M.Domain}

/-- 用于本级选值的低名字。只要求覆盖实际可问的三元组，
不要求名字序列在载体内，也不要求它生成所有元素。 -/
def Rk_basis_d (l : M.Models KP) (ω A θ D σ : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) : Prop :=
  ∃ β U, M.IsLimitOrdinal β ∧ Ja_value_d A β U ∧ Ra_height_d σ U ∧ M.MemberSubset U X ∧
    ∃ g, Rk_prev_d l ω c X θ D g ∧ ∃ Φ : M.Domain → M.Domain → Prop,
      Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1)) ∧ Rk_cover_d X D σ U Φ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (ht : Ra_height_d θ X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (layer : Rg_level_d k ω c X θ n D σ) (high : Rth_above_d k ω c X θ ω n)
include ht old layer high

omit ht old layer high hw oa lx in
/-- 全域生成足以覆盖合法的整表输入。 -/
theoremₛ Rk_basis_d.of_span_l {g : Ru_kind M}
    (lim : M.IsLimitOrdinal β) (lu : Ja_value_d A β U) (hu : Ra_height_d σ U)
    (ux : M.MemberSubset U X) (prior : Rk_prev_d k ω c X θ D g)
    (span : Ru_span_d hs g U) : Rk_basis_d k ω A θ D σ hs := by
  haveₛ⟨Φ,test,names⟩ := span
  exact ⟨β,U,lim,lu,hu,ux,g,prior,Φ,test,fun w hit =>
    names _ (hit.mem_l Z cl.1 (fun _ h => ux _ ((hu _).mp h).1))⟩

/-- 投射等于全高度时，实际三元组本身就是低名字。 -/
theoremₛ Rg_level_d.height_basis_l (eq : σ = θ) : Rk_basis_d k ω A θ D σ hs := by
  subst σ
  haveₛ⟨_,β,U,lb,lu,hu,ux⟩ := layer.theory.prefix_l Z hw oa lx ht hs cl old high layer.wide
  haveₛ⟨g,_,prior⟩ := layer.prev_l Z hw oa lx hs cl ht old high
  have ab := ja_index_le_of_ordinals_l Z hw oa lb.1 lx lu (fun i ix oi => ((hu _).mp ((ht _).mpr ⟨ix,oi⟩)).1)
  have xu := ja_value_mono_l K ab lx lu
  have eq := Z.1.eq_of_same_members U X fun y => ⟨ux y,xu y⟩
  exact Rk_basis_d.of_span_l Z hs cl lb lu hu ux prior
    (by rw [eq]; exact ru_identity_l Z hw oa lx hs prior.ready)

/-- 低名字只需在合法输入上存在。同一固定参数配合不同的纯公式即可，
统一程序由有限支持编译得出。 -/
theoremₛ Rg_level_d.terms_basis_l {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
    (px : M.mem p X) (terms : ∀ w, Rg_input_d X D σ w → Rp_term_d ω σ hs g p w) :
    Rk_basis_d k ω A θ D σ hs := by
  haveₛ⟨_,β,U,lb,lu,hu,ux⟩ := layer.theory.prefix_l Z hw oa lx ht hs cl old high layer.wide
  have cu := (ja_value_closed_l K lb.1 lu).1
  have low : M.MemberSubset σ U := fun _ h => ((hu _).mp h).1
  have lim := hu.nonempty_limit_l Z lb.1 lu (low _ layer.wide)
  have sub : M.MemberSubset σ X := fun _ h => ux _ (low _ h)
  refine ⟨β,U,lb,lu,hu,ux,g,prior,Rp_value_d k hs g p,
    rp_value_l Z hs (ja_value_trans_l K lx) g px,fun w input => ?_⟩
  haveₛ⟨Q,_,fin,small,one⟩ := (terms w input).uniform_l Z hw oa lx hs cl lim sub
  exact ⟨Q,rd_finite_mem_l Z hw cu (low _ layer.wide) fin (fun _ h => low _ (small _ h)),one⟩

/-- 一个一级单值生成参数也能提供前一级语言所需的逐输入定义。 -/
theoremₛ Rg_level_d.program_terms_l (px : M.mem p X) (gen : Ra_r1_gen_d k ω c X σ p) :
    ∃ g, Rk_prev_d k ω c X θ D g ∧ ∀ w, Rg_input_d X D σ w → Rp_term_d ω σ hs g p w := by
  haveₛ⟨g,_,prior⟩ := layer.prev_l Z hw oa lx hs cl ht old high
  have top : Ru_top_d k ω c X θ ω n D σ g := ⟨ht,layer,prior,layer.wide⟩
  have all := gen.top_l Z hw oa lx hs cl top px
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  exact ⟨g,prior,fun w input => all w (input.mem_l Z cl.1 (fun _ h => sub _ ((height _).mp h).1))⟩

end YesMetaZFC.SetTheory.InnerModel
