import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInnerFloor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeNonincrease

/-! # 首个低投射及其后所有纯理论行的投射 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω Y e S j i x r h H D F β m E B L G ρ σ : M.Domain}
variable {θ K τ n l κ : M.Domain}

variable (l : M.Models KP) in
/-- 从 n 起的每一行都取同一投射，且在此前的每一行投射都严格更高。 -/
set_predicate Rth_tail_d / rth_tail_m (ω e Y θ n κ) in M using l,l.1 :=
  ⟪n ∈ ω ∧ ∀ m ∈ ω, ∃ G, ∃ ρ, Rth_level_d(ω,e,Y,θ,m,G,ρ) ∧
    (m ∈ n → κ ∈ ρ) ∧ (n ⊆ m → Formula.satisfies_extensionalEq_iff_eq(ρ,κ))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (ht : Ra_height_d θ Y) (sy : Spred_d I e Y H S)
    (floor : Rth_floor_d k ω e Y θ κ) (drop : Rth_drop_d k ω e Y θ κ n D ρ)
include hw ob ly ht sy floor drop

/-- 仅在投射已等于 κ 的行作一次不增比较。因此不必另造
其他投射的初段层，也不要求解释谓词在 Y 中可截取。 -/
theoremₛ Rth_floor_d.stable_l (nm : M.MemberSubset n m)
    (lev : Rth_level_d k ω e Y θ m G σ) : σ = κ := by
  haveₛ⟨_,yy⟩ := sy.1.2.1
  have ot := (ht.nonempty_limit_l Z ob ly yy).1
  have start {F r} (h : Rth_level_d k ω e Y θ n F r) : r = κ :=
    (h.unique_l Z hw ot drop.1).2.trans (floor.exact_l Z drop)
  apply hw.induction (fun j => M.MemberSubset n j →
    ∀ F r, Rth_level_d k ω e Y θ j F r → r = κ) ?_ ?_ ?_ m lev.unfold_l.1 nm G σ lev
  · obtainₛ E,read := ⟪j ∈ ω | n ⊆ j → ∀ F r, Rth_level_d(ω,e,Y,θ,j,F,r) → r = κ⟫
    exact ⟨E,read⟩
  · intro j zero sub F r h
    have eq := Z.1.eq_of_same_members j n fun i => ⟨fun x => (zero _ x).elim,sub i⟩
    exact start (eq ▸ h)
  intro i iw ih j step sub F r h
  rcases (hw.isOrdinal k).compare_eq_l Z.1 drop.1.unfold_l.1 h.unfold_l.1 with eq | lt | gt
  · exact start (eq.symm ▸ h)
  case inr.inr => exact (KP.mem_irrefl_d k _ (sub _ gt)).elim
  have ni : M.MemberSubset n i := ((step n).mp lt).elim ((hw.isOrdinal k).mem iw |>.transitive n)
    (fun eq _ hn => (eq _).mp hn)
  haveₛ⟨L,τ,old,next⟩ := h.prev_l hw step
  obtain rfl := ih ni L τ old
  have stage : Rg_level_d k ω e Y θ i L τ := ⟨old,floor.wide,floor.initial⟩
  have high := stage.next_le_l Z hw ob ly sy ht next h.unfold_l.2.1
  exact Z.1.eq_of_same_members r τ fun x => ⟨high x,floor.lower _ _ _ h x⟩

/-- 各行存在且从首个低级起投射恒定，涵盖全部内部自然数。 -/
theoremₛ Rth_floor_d.tail_l : Rth_tail_d k ω e Y θ n κ := by
  haveₛ⟨_,yy⟩ := sy.1.2.1
  have ot := (ht.nonempty_limit_l Z ob ly yy).1
  refine ⟨drop.1.unfold_l.1,?_⟩
  intro m mw
  haveₛ⟨G,σ,lev⟩ := rth_level_exists_l Z hw ot e Y m mw
  exact ⟨G,σ,lev,fun mn => drop.2.2 m mn _ _ lev,
    fun nm => floor.stable_l Z hw ob ly ht sy drop nm lev⟩

end YesMetaZFC.SetTheory.InnerModel
