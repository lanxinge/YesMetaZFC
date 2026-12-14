import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageObject
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasurePowerBound

/-! # 同一测度层内的小行面板：所有列型在有界段已经出现

不假定行号有不可数共尾数。面板自身须属于可迭代层，不能以任意外部
枚举代替。若没有有界代表，真迭代后在旧临界点以前仍未出现的新列型
由幂集保持拉回，矛盾。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ X U Y V B j R S v : M.Domain}
  {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z

section
variable (e : Extensional M) in
set_predicate Dj_panel_d / dj_panel_m (κ v R) in M using e :=
  ⟪∃ b ∈ κ, ∀ z ∈ κ, ∃ y ∈ b, ∀ i ∈ v,
    rd_entry0_sat_l(i,z,R) ↔ rd_entry0_sat_l(i,y,R)⟫

variable (e : Extensional M) in
private set_predicate Dj_pattern_d / dj_pattern_m (κ v R P) in M using e :=
  ⟪∃ y ∈ κ, ∀ i ∈ v, i ∈ P ↔ rd_entry0_sat_l(i,y,R)⟫

private theoremₛ dj_panel_delta_l {n} (a b c : Term n) : (dj_panel_m a b c).IsDelta0 :=
  .existsMem _ (.forallMem _ (.existsMem _ (.forallMem _
    (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

/-- 原层上任意 v 行，所有列型都有统一有界的代表。 -/
theoremₛ Dj_iterable_d.panel_l (it : Dj_iterable_d k κ X U) (ux : M.MemberSubset U X)
    (vk : M.mem v κ) (rx : M.mem R X) : Dj_panel_d κ v R := by
  have ok := (it.stage_l Z).ordinal
  obtain_dep ⟨δ,Y,V,_,_,kd,_,p,_⟩ := dj_compare_l Z ok it it
  obtain_dep ⟨f,leg⟩ := p.leg_l Z
  obtain ⟨s,_,⟨a,oa,ly⟩,fix⟩ := leg.base_l Z ux
  have fn := (s.inject_l Z).1
  obtain_dep ⟨T,ty,rt⟩ := fn.2.2 R rx
  let φ : Formula 1 3 := dj_panel_m (.bound 0) (.bound 1) (.bound 2)
  let ρ (d h : M.Domain) : Env M 3 := ⟨fun i => [d,v,h].get i,fun _ => v⟩
  have read d h : Formula.satisfies (ρ d h) φ ↔ Dj_panel_d d v h := dj_panel_sat_l Z.1 ..
  apply (read κ R).mp
  apply (s.delta_l Z (p := φ) (dj_panel_delta_l ..)
    (dj_panel_m_freeClosed _ _ _ rfl rfl rfl) (ρ κ R) (ρ δ T)
    (Fin.cases s.move (Fin.cases (fix v vk) (Fin.cases rt (fun i => i.elim0))))).mpr
  apply (read δ T).mpr
  refine ⟨κ,kd,?_⟩
  intro z zd
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let η : Env M 2 := ⟨Fin.cases z (fun _ => T),fun _ => z⟩
  have sat i : ψ.denote η i ↔ Rd_entry_d i z T := readₛ rd_entry0_sat_l Z.1 ..
  have zy := s.trans δ (fn.output_mem_of_pairMember s.move) z zd
  have vy := fn.output_mem_of_pairMember (fix v vk)
  obtain_dep ⟨P,py,cut⟩ := ja_separation_l Z oa ly vy ψ η (Fin.cases zy (fun _ => ty))
  have sub : M.MemberSubset P v := fun i h => ((cut i).mp h).1
  have px := (p.subsets_l Z (fun i h => ok.transitive v vk i (sub i h))).mpr py
  obtain_dep ⟨P',_,pp⟩ := fn.2.2 P px
  obtain_dep ⟨_,_,_,_,l,r,m⟩ := s.graph
  obtain_dep ⟨_,_,lx⟩ := s.level
  have same := m.low_subset_l Z l r (ja_value_trans_l K lx) s.trans
    (fun i hi => fix i (ok.transitive v vk i hi)) (fix v vk) pp (.inl sub)
  subst P'
  let χ : Formula 1 4 := dj_pattern_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  let σ (d h : M.Domain) : Env M 4 := ⟨fun i => [d,v,h,P].get i,fun _ => v⟩
  have see d h : Formula.satisfies (σ d h) χ ↔ Dj_pattern_d d v h P := dj_pattern_sat_l Z.1 ..
  have eq := s.delta_l Z (p := χ) (.existsMem _ (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))))
    (dj_pattern_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (σ κ R) (σ δ T)
    (Fin.cases s.move (Fin.cases (fix v vk) (Fin.cases rt (Fin.cases pp (fun i => i.elim0)))))
  have cv i (iv : M.mem i v) : M.mem i P ↔ Rd_entry_d i z T :=
    (cut i).trans ((and_iff_right iv).trans (sat i))
  obtain_dep ⟨y,yk,old⟩ := (see κ R).mp (eq.mpr ((see δ T).mpr ⟨z,zd,cv⟩))
  refine ⟨y,yk,fun i iv => (cv i iv).symm.trans ((old i iv).trans ?_)⟩
  let ν (h : M.Domain) : Env M 3 := ⟨fun a => [i,y,h].get a,fun _ => i⟩
  let θ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have read' h : Formula.satisfies (ν h) θ ↔ Rd_entry_d i y h := rd_entry0_sat_l Z.1 ..
  exact (read' R).symm.trans ((s.delta_l Z (p := θ) (rd_entry0_delta_l ..)
    (by simp -implicitDefEqProofs [θ]) (ν R) (ν T)
    (Fin.cases (fix i (ok.transitive _ vk _ iv)) (Fin.cases (fix y yk)
      (Fin.cases rt (fun a => a.elim0))))).trans (read' T))

variable (e : Extensional M) in
private set_predicate Dj_panel_at_d / dj_panel_at_m (κ v R b) in M using e :=
  ⟪∀ z ∈ κ, ∃ y ∈ b, ∀ i ∈ v, rd_entry0_sat_l(i,z,R) ↔ rd_entry0_sat_l(i,y,R)⟫

/-- 给定原逆坍塌中一张行数小于 κ 的面板，同一个 κ 以下点同时
重放任意指定的整列（含真假两向）。因而不需要行号集在更小序数有界。 -/
theoremₛ Dj_hull_map_d.replay_panel_l (hw : M.IsOmega ω)
    (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    (it : Dj_iterable_d k δ Y V) (vy : M.MemberSubset V Y)
    (vk : M.mem v κ) (rs : Rd_entry_d R S j) (sy : M.mem S Y) :
    ∃ b, M.mem b κ ∧ ∀ z, M.mem z δ → ∃ y, M.mem y b ∧
      ∀ i, M.mem i v → (Rd_entry_d i z S ↔ Rd_entry_d i y R) := by
  let m := g.toLr_map_d
  let φ : Formula 1 3 := dj_panel_m (.bound 0) (.bound 1) (.bound 2)
  let ρ (d h : M.Domain) : Env M 3 := ⟨fun i => [d,v,h].get i,fun _ => v⟩
  have read d h : Formula.satisfies (ρ d h) φ ↔ Dj_panel_d d v h := dj_panel_sat_l Z.1 ..
  have eq := m.delta_l Z hw φ (dj_panel_m_freeClosed _ _ _ rfl rfl rfl)
    (dj_panel_delta_l ..) (ρ κ R) (ρ δ S)
    (Fin.cases g.move (Fin.cases (g.fixed v vk) (Fin.cases rs (fun i => i.elim0))))
  have vd := (it.stage_l Z).ordinal.transitive _ g.upper _ vk
  obtain_dep ⟨b,bk,low⟩ := (read κ R).mp (eq.mpr ((read δ S).mpr (it.panel_l Z vy vd sy)))
  let ψ : Formula 1 4 := dj_panel_at_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  let ν (d h : M.Domain) : Env M 4 := ⟨fun i => [d,v,h,b].get i,fun _ => v⟩
  have sat d h : Formula.satisfies (ν d h) ψ ↔ Dj_panel_at_d d v h b := dj_panel_at_sat_l Z.1 ..
  have lift := m.delta_l Z hw ψ (dj_panel_at_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (.forallMem _ (.existsMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))
    (ν κ R) (ν δ S) (Fin.cases g.move (Fin.cases (g.fixed v vk)
      (Fin.cases rs (Fin.cases (g.fixed b bk) (fun i => i.elim0)))))
  refine ⟨b,bk,?_⟩
  intro z zd
  obtain_dep ⟨y,yb,col⟩ := (sat δ S).mp (lift.mp ((sat κ R).mpr low)) z zd
  exact ⟨y,yb,fun i iv => (col i iv).trans ((m.entry_l Z hw
    (g.fixed i (g.limit.1.transitive v vk i iv)) (g.fixed y (g.limit.1.transitive b bk y yb)) rs).symm)⟩
end

end YesMetaZFC.SetTheory.InnerModel
