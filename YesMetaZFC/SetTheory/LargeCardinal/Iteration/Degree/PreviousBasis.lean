import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ShiftGeneration

/-! # 复制所需前一级参数的递推
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d g A n h D F q p w α η m E L c' U A' : M.Domain}
variable {σ ν θ R' K l : M.Domain}

/-- 下一步所需的前级条件。首行没有输入级，后继行只检查紧邻的前一行。
只对实际可能触发低名缺口的严格内部极限投射要求生成参数。 -/
def Ilc_basis_d (l : M.Models KP) (ω θ n : M.Domain) (sx : Spred_d (kp_pair_l l) c X A R) : Prop :=
  ∀ m D σ, M.SuccessorOf n m → Rth_level_d l ω c X θ m D σ → M.mem σ θ → M.IsLimitOrdinal σ →
    ∃ p, M.mem p X ∧ Rp_row_gen_d l ω θ m σ sx p

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sx : Spred_d I c X A R)
include Z sx

/-- 生成参数能命名每份合法输入，满高度时则没有严格内部的投射。 -/
theoremₛ Ilc_basis_d.complete_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (basis : Ilc_basis_d k ω θ n sx) : ¬ Ili_missing_d k ω θ n sx := by
  rintro ⟨m,D,σ,su,row,st,lim,g,tag,_,fail⟩
  haveₛ⟨p,px,gen⟩ := basis m D σ su row st lim
  haveₛ⟨w,wx,_,no⟩ := fail _ px
  exact no (gen.read_l Z hw ot sx tag w wx)

/-- 在实际作用上，前级条件同时排除当前缺口并传给作用后模型。
即使没有给出作用行的生成性，前一行的传递也成立。 -/
theoremₛ Ili_action_d.basis_l (su : Spred_d I c' U A' R')
    (src : Ili_action_d k ω θ n c X A R d L F U c' A' R' j)
    (hx : Ra_height_d θ X) (hu : Ra_height_d α U) (basis : Ilc_basis_d k ω θ n sx) :
    (¬ Ili_missing_d k ω θ n sx) ∧ Ilc_basis_d k ω α n su := by
  obtain ⟨_,_,_,_,_,g,tag,act⟩ := src
  haveₛ⟨_,_,oa,lx,_⟩ := act.quot.order
  haveₛ⟨_,xx⟩ := sx.1.2.1
  have ot := (hx.nonempty_limit_l Z oa lx xx).1
  have hw := act.quot.source.omega
  refine ⟨basis.complete_l Z sx hw ot,?_⟩
  intro m E ν step row va _
  cases g with
  | one =>
    change Num_d 0 n at tag
    exact (tag m step.predecessor_mem).elim
  | step η _ D σ =>
    obtain ⟨eq,sm,prev⟩ := tag
    subst η
    obtain rfl := step.predecessor_eq Z.1 (hw.members_areOrdinals k _ row.unfold_l.1) sm
    have img := (act.row_l Z hu prev row (fun _ h => h)).1
    have st : M.mem σ θ := by
      rcases img.value with sv | ⟨_,height⟩
      · exact (hx _).mpr ⟨act.elementary.inject.1.input_mem_of_pairMember sv,prev.unfold_l.2.1.ordinal_l ot⟩
      exact (KP.mem_irrefl_d k _ ((height _).mpr ((hu _).mp va))).elim
    have lim := (act.lower_limit_l Z prev fun _ h => h).1
    haveₛ⟨p,px,gen⟩ := basis _ _ _ step prev st lim
    chaseₛ [act.elementary.inject] at p as ⟨q,qu,pq⟩
    haveₛ⟨_,_,other,_,next⟩ := act.previous_generator_l Z hu step ⟨rfl,step,prev⟩ prev pq gen
    haveₛ⟨⟨_,_,_,_,_,_,ob,lu⟩,_⟩ := act.quot.level_l Z
    obtain ⟨rfl,rfl⟩ := row.unique_l Z hw (hu.nonempty_limit_l Z ob lu qu).1 other
    exact ⟨q,qu,next⟩

end YesMetaZFC.SetTheory.LargeCardinal
