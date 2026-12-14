import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStagePanel

/-! # 层内编号族上每个实际种子的可数交

只在 κ 使用背景的可数上界，不在首漏基数 v 要求任何共尾度。
T 与编号 f 均为 X 中实际元素，分别给出相应的行和行号；结论对
来自背景的任意序列 F 成立，不要求 F 在 X 或 K 中。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ X U Y V B j R S T f z r : M.Domain}
  {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Dj_sheet_d / dj_sheet_m (κ T f p) in M using e :=
  ⟪∃ x ∈ T, ∃ i ∈ κ, rd_entry0_sat_l(x,i,f) ∧ ∃ a ∈ κ, a ∈ x ∧ kpair0_sat_l(p,i,a)⟫

private theoremₛ dj_internal_sheet_l {U a}
    (oa : M.IsOrdinal a) (lev : Ja_value_d U a X) (kx : M.mem κ X)
    (tx : M.mem T X) (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f T κ) :
    ∃ R, M.mem R X ∧ ∀ x i, Rd_entry_d x i f → ∀ y, M.mem y κ →
      (M.mem y x ↔ Rd_entry_d i y R) := by
  obtain_dep ⟨Q,qx,sq⟩ := ja_prod_l k (ja_value_closed_l K oa lev).1 kx kx
  let ρ : Env M 3 := ⟨fun i => [κ,T,f].get i,fun _ => f⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ dj_sheet_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.existsMem _ (.conj (.mem ..) (kpair0_delta_l ..))))) }
  have sat p : φ.denote ρ p ↔ Dj_sheet_d κ T f p := readₛ dj_sheet_sat_l Z.1 ..
  obtain_dep ⟨R,rx,read⟩ := ja_separation_l Z oa lev qx φ ρ
    (Fin.cases kx (Fin.cases tx (Fin.cases fx (fun i => i.elim0))))
  refine ⟨R,rx,?_⟩
  intro x i xi y yk
  constructor
  · intro yx
    obtain_dep ⟨p,pair⟩ := I.total i y
    have ik := inj.1.output_mem_of_pairMember xi
    exact ⟨p,pair,(read p).mpr ⟨(sq p).mpr ⟨i,ik,y,yk,pair⟩,(sat p).mpr
      ⟨x,inj.1.input_mem_of_pairMember xi,i,ik,xi,y,yk,yx,pair⟩⟩⟩
  · rintro ⟨p,pair,pr⟩
    obtain_dep ⟨w,_,b,_,wb,t,_,tw,bt⟩ := (sat p).mp ((read p).mp pr).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair bt
    exact inj.2 w x i wb xi ▸ tw

variable (hw : M.IsOmega ω) (g : Dj_hull_map_d k ω μ δ κ B j Φ)
include hw g

private theoremₛ Dj_hull_map_d.sheet_row_l {x y i}
    (rs : Rd_entry_d R S j) (xy : Rd_entry_d x y j) (ik : M.mem i κ)
    (row : ∀ a, M.mem a κ → (M.mem a x ↔ Rd_entry_d i a R)) :
    ∀ z, M.mem z δ → (M.mem z y ↔ Rd_entry_d i z S) := by
  let ρ (a b c : M.Domain) : Env M 4 := ⟨fun n => [a,b,i,c].get n,fun _ => b⟩
  let φ : Formula 1 4 := Formula.forallMem .newest (.iff (.mem .newest (.bound 2))
    (rd_entry0_m (.bound 3) .newest (.bound 4)))
  have read a b c : Formula.satisfies (ρ a b c) φ ↔
      ∀ t, M.mem t a → (M.mem t b ↔ Rd_entry_d i t c) := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  have law := g.toLr_map_d.delta_l Z hw φ (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))) (ρ κ x R) (ρ δ y S)
    (Fin.cases g.move (Fin.cases xy (Fin.cases (g.fixed i ik) (Fin.cases rs (fun i => i.elim0)))))
  exact (read δ y S).mp (law.mp ((read κ x R).mpr row))

/-- 任一 X 内可编号族，所有派生滤子的可数交都真实非空。 -/
theoremₛ Dj_hull_map_d.sheet_meet_l {H F}
    (wk : Lr_wide_d ω κ) (xy : Rd_entry_d X Y j)
    (src : Dj_iterable_d k κ X U) (dst : Dj_iterable_d k δ Y V) (vy : M.MemberSubset V Y)
    (tx : M.mem T X) (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f T κ)
    (res : M.IsRestrictionOf I r j X) (zd : M.mem z δ) (pos : Ed_filter_d I r z κ H)
    (fn : Fn0_d ω H F) (covered : ∀ i x, Rd_entry_d i x F → M.mem x T) :
    ∃ y, M.mem y κ ∧ ∀ i x, Rd_entry_d i x F → M.mem y x := by
  have st := src.stage_l Z
  obtain_dep ⟨a,oa,lev⟩ := st.level
  obtain_dep ⟨R,rx,row⟩ := dj_internal_sheet_l Z oa lev st.index tx fx inj
  let m := g.toLr_map_d
  obtain_dep ⟨S,rs⟩ := m.value_l (m.trans X (m.src_l xy) R rx)
  have sy := (m.mem_l Z hw rs xy).mp rx
  have ft : Fn0_d ω T F := fn.retarget_l covered
  obtainₛ h,hf,read := ⟪f ∘ F⟫ via (fn0_function_l k ft), inj.1
  obtain_dep ⟨γ,gk,low⟩ := wk h (fn0_of_function_l k hf)
  obtain_dep ⟨b,bk,cover⟩ := g.replay_panel_l Z hw dst vy gk rs sy
  obtain_dep ⟨y,yb,hit⟩ := cover z zd
  have yk := g.limit.1.transitive b bk y yb
  refine ⟨y,yk,?_⟩
  intro n x nx
  obtain_dep ⟨i,ik,xi⟩ := inj.1.2.2 x (covered n x nx)
  have ig := low n i ((read n i).mpr ⟨(fn.bound_l nx).1,x,nx,xi⟩)
  obtain_dep ⟨_,w,xw,zw⟩ := (pos x).mp (fn.bound_l nx).2
  have high := g.sheet_row_l Z hw rs ((res.2 _ _).mp xw).2 ik (row x i xi)
  exact (row x i xi y yk).mpr ((hit i ig).mp ((high z zd).mp zw))

end YesMetaZFC.SetTheory.InnerModel
