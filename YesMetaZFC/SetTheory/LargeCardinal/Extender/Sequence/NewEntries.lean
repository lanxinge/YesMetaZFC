import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Change
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Amenability

/-! # 共尾像中新记录的行号、内容和截面
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d γ P i x y A V t h D F q p α η m E : M.Domain}
variable {Q U W K : M.Domain}

/-- 行号 i 的每段都有精确的内部截面。 -/
set_predicate Eg_row_cuts_d / eg_row_cuts_m (V i Q) in M :=
  ⟪∀ t ∈ V, ∃ E ∈ V, E ⊆ t ∧ ∀ y ∈ t, y ∈ E ↔ rd_entry0_sat_l(i,y,Q)⟫

variable (l : M.Models KP) in
private set_predicate Eg_new_entry_d / eg_new_entry_m (V i p Q) in M using l,l.1 :=
  ⟪Ra_height_part_d(i,V) ∧ (∃ t ∈ V, kpair0_sat_l(p,i,t)) ∧ Eg_row_cuts_d(V,i,Q)⟫

private theoremₛ eg_new_entry_delta_l {m} (V i p Q : Term m) :
    (eg_new_entry_m V i p Q).IsDelta0 :=
  .conj (ra_height_part_delta_l ..) (.conj (.existsMem _ (kpair0_delta_l ..))
    (.forallMem _ (.existsMem _ (.conj (.atom ..)
      (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..)))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 行号由新条目的第一坐标给出。后继层对配对封闭，
故谓词在这一层上的迹已经决定该行的所有截面。 -/
private theoremₛ Eg_row_cuts_d.change_l (tr : M.TransitiveSet V)
    (step : Ja_step_d A V W) (iw : M.mem i W)
    (same : ∀ x, M.mem x W → (M.mem x Q ↔ M.mem x P))
    (cuts : Eg_row_cuts_d V i Q) : Eg_row_cuts_d V i P := by
  haveₛ⟨cl,sub,_⟩ := ja_step_spec_l K step
  intro t tv
  haveₛ⟨E,ev,et,read⟩ := cuts t tv
  refine ⟨E,ev,et,fun y yt => (read y yt).trans (exists_congr fun p => and_congr_right fun py =>
    same _ (cl.1 .opair i y i iw (sub _ (tr _ tv _ yt)) iw p (rd_opair_value_l Z.1 py)))⟩

/-- 沿共尾图反射指定新记录的格式错误或它所在整行的截面缺失。 -/
theoremₛ eg_new_entry_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X) (acc : Ra_acceptable_d k A α)
    (fin : Ra_fin_map_d k X A Y P j) (co : Ra_cofinal_d Y j)
    (lim : M.IsLimitOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (eg : M.mem η γ) (lv : InnerModel.Ja_value_d P η V) (step : Ja_step_d P V W)
    (pp : M.mem p P) (pw : M.mem p W) (out : ¬ M.mem p V) :
    Eg_unreadable_d k ω A α ∨ Ra_height_d η V ∧
      (∃ t, M.mem t V ∧ KPair_d M p η t) ∧ Eg_row_cuts_d V η P := by
  refine Classical.or_iff_not_imp_right.mpr ?_
  intro bad
  let φ : Formula 1 4 := .neg (eg_new_entry_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
  have read V i p R : Formula.satisfies
      (⟨Fin.cases V (Fin.cases i (Fin.cases p (fun _ => R))),fun _ => j⟩ : Env M 4) φ ↔
      ¬ (Ra_height_d i V ∧ (∃ t, M.mem t V ∧ KPair_d M p i t) ∧ Eg_row_cuts_d V i R) := by
    apply (Formula.satisfies_neg_iff ..).trans
    exact not_congr ((eg_new_entry_sat_l k ..).trans (and_congr ra_height_part_iff_l Iff.rfl))
  haveₛ⟨i,U,D,q,Q,ia,lu,next,qa,qd,qu,same,no⟩ := fin.change_l Z co oa lx lim ly eg lv step pp pw out φ
    (.neg (eg_new_entry_delta_l ..)) (by closedₛ) (by
      intro R same
      apply (read _ _ _ R).mpr
      rintro ⟨ht,⟨t,tv,tag⟩,cuts⟩
      have tr := ja_value_trans_l K lv
      have iw := (tag.mem_l M (ja_step_trans_l K tr step) pw).1
      exact bad ⟨ht,⟨t,tv,tag⟩,cuts.change_l Z tr step iw same⟩)
  refine ⟨i,U,D,q,ia,lu,next,qa,qd,qu,fun valid => ?_⟩
  haveₛ⟨t,d,F,key,tu,row,_⟩ := valid.first_l Z hw (oa.mem ia) lu next
    (fun x h => acc x (oa.transitive _ ia _ h)) qd qu
  have tr := ja_value_trans_l K lu
  have iw := (key.mem_l M (ja_step_trans_l K tr next) qd).1
  have cuts : Eg_row_cuts_d U i A := by
    intro y yu
    haveₛ⟨E,eu,part⟩ := row.cuts_l Z hw (fun x h => acc x (oa.transitive _ ia _ h)) yu
    exact ⟨E,eu,fun _ h => ((part _).mp h).1,fun _ h => (part _).trans (and_iff_right h)⟩
  exact (read _ _ _ Q).mp no ⟨(row.level_l Z).2.2.1,⟨t,tu,key⟩,
    cuts.change_l Z tr next iw (fun x h => (same x h).symm)⟩

end YesMetaZFC.SetTheory.LargeCardinal
