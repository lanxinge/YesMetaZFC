import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRanked
import YesMetaZFC.SetTheory.Collapse.NumericReference

/-! # 固定序数副本上的下降秩 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

/-- 数字秩的值落在共用序数代码的载体 E，下降只查询它的实际关系 S。 -/
set_predicate Il_rank_num_d / il_rank_num_m (D R E S F) in M :=
  ⟪Fn0_d(D,E,F) ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ a ∈ E, ∀ b ∈ E,
    rd_entry0_sat_l(x,y,R) → rd_entry0_sat_l(x,a,F) → rd_entry0_sat_l(y,b,F) → rd_entry0_sat_l(a,b,S)⟫

theorem il_rank_num_delta_l {n} (D R E S F : Term n) : (il_rank_num_m D R E S F).IsDelta0 := by
  refine .conj (fn0_delta_l ..) ?_
  iterate 4 apply Formula.IsDelta0.forallMem
  exact .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

variable (kp : M.Models KP)
include kp

/-- 在 KP 中用共用序数副本的正向图读回实际秩。 -/
theorem Il_rank_num_d.read_l {D R E S F θ j : M.Domain}
    (num : Il_rank_num_d D R E S F) (ord : Wc_iso_d E S θ j) :
    ∃ g, Cp0_d D E θ F j g ∧ Il_real_rank0_d D R θ g := by
  obtain ⟨g,h⟩ := cp0_exists_l kp num.1 ord.function
  refine ⟨g,h,h.1,fun x xD y yD a aθ b bθ xy xa yb => ?_⟩
  obtain ⟨i,iE,xi⟩ := num.1.2.1 x xD
  obtain ⟨k,kE,yk⟩ := num.1.2.1 y yD
  exact (ord.member i iE k kE a aθ b bθ ((h.value_l num.1 ord.function xi).mp xa)
    ((h.value_l num.1 ord.function yk).mp yb)).mp (num.2 x xD y yD i iE k kE xy xi yk)

/-- 给定真实序数的固定数字副本，原下降秩通过其逆坐标进入数字检验。
    原图和换码后的图逐点交换。 -/
theorem Il_real_rank0_d.number_l {D R E S g θ j : M.Domain}
    (rank : Il_real_rank0_d D R θ g) (ord : Wc_iso_d E S θ j) :
    ∃ F, Il_rank_num_d D R E S F ∧ Cp0_d D E θ F j g := by
  obtain ⟨k,kn,back⟩ := fn0_inverse_l kp ord.function (ord.bijection_l kp).1.2
    (fun a ha => (ord.onto a ha).imp fun _ h => h.2)
  obtain ⟨F,h⟩ := cp0_exists_l kp rank.1 kn
  have through x (xD : M.mem x D) :
      ∃ a n, M.mem a θ ∧ M.mem n E ∧ Rd_entry_d x a g ∧ Rd_entry_d x n F ∧ Rd_entry_d n a j := by
    obtain ⟨a,aθ,n,nE,xa,an,xn⟩ := h.2 x xD
    exact ⟨a,n,aθ,nE,xa,xn,(back a n).mp an⟩
  refine ⟨F,⟨h.1,fun x xD y yD n nE m mE xy xn ym => ?_⟩,⟨rank.1,?_⟩⟩
  · obtain ⟨a,i,aθ,iE,xa,xi,ia⟩ := through x xD
    obtain ⟨b,k,bθ,kE,yb,yk,kb⟩ := through y yD
    have eq₀ := h.1.2.2 x xD n nE i iE xn xi
    have eq₁ := h.1.2.2 y yD m mE k kE ym yk
    exact eq₀.symm ▸ eq₁.symm ▸ (ord.member i iE k kE a aθ b bθ ia kb).mpr
      (rank.2 x xD y yD a aθ b bθ xy xa yb)
  · intro x xD
    obtain ⟨a,n,aθ,nE,xa,xn,na⟩ := through x xD
    exact ⟨n,nE,a,aθ,xn,na,xa⟩

end YesMetaZFC.SetTheory.Pmax
