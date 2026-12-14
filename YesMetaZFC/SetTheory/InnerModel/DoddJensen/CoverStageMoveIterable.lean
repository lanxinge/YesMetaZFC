import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveBase

/-! # 真实提升层的可数完备性与可迭代性

对背景模型中的每一条 ω 列，在背景 ZFC 中同时为各项选一枚旧正集。
此选择图不必属于旧层。原来的可数完备性给出共同点，送像后即为新列
的共同点。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} {ω κ δ H W T V m d : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_sub_mark_d / dj_sub_mark_m (m F i B) in M using e :=
  ⟪∃ y t, rd_entry0_sat_l(B,y,m) ∧ rd_entry0_sat_l(i,t,F) ∧ y ⊆ t⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_bounded_map_d
variable (s : Dj_bounded_map_d H T m)
include C s

theoremₛ base_cc_l (dd : Rd_entry_d δ d m) (src : Dj_cc_d ω δ W)
    (base : ∀ t, M.mem t V → ∃ B B', M.mem B W ∧ Rd_entry_d B B' m ∧ M.MemberSubset B' t) :
    Dj_cc_d ω d V := by
  intro F fn
  let ρ : Env M 2 := ⟨Fin.cases m (fun _ => F),fun _ => m⟩
  let φ : BinarySchema 2 := ⟨closedₛ dj_sub_mark_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have read i B : φ.denote ρ i B ↔ Dj_sub_mark_d m F i B := by
    simp only [φ,schema_eval,dj_sub_mark_sat_l Z.1]
    rfl
  obtain_dep ⟨G,fg,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := W) (by
    intro i iw
    obtain_dep ⟨t,tv,it⟩ := fn.2.1 i iw
    obtain_dep ⟨B,B',bw,bb,sub⟩ := base t tv
    exact ⟨B,bw,(read i B).mpr ⟨B',t,bb,it,sub⟩⟩)
  obtain_dep ⟨p,pd,hit⟩ := src G (fn0_of_function_l k fg)
  obtain_dep ⟨q,_,pq⟩ := s.graph.2.1 p (s.source δ (s.graph.bound_l dd).1 p pd)
  refine ⟨q,(s.member_l pq dd).mp pd,?_⟩
  intro i t it
  obtain_dep ⟨B,_,ib⟩ := fg.2.2 i (fn.bound_l it).1
  obtain_dep ⟨B',t',bb,it',sub⟩ := (read i B).mp (sel i B ib)
  exact (fn0_function_l k fn).1.2 i t' t it' it ▸ sub _ ((s.member_l pq bb).mp (hit i B ib))

theoremₛ move_iterable_l (hw : M.IsOmega ω) (src : Dj_stage_d δ H W)
    (wh : M.MemberSubset W H) (cc : Dj_cc_d ω δ W) (kd : M.mem κ δ) (dd : Rd_entry_d δ d m)
    (range : ∀ t, M.mem t T → ∃ S S' F, M.mem S H ∧ M.mem F H ∧ Fn0_d κ S F ∧
      (∀ x, M.mem x S → ∃ i, M.mem i κ ∧ Rd_entry_d i x F) ∧ Rd_entry_d S S' m ∧ M.mem t S') :
    ∃ V, M.MemberSubset V T ∧ Ra_fin_map_d k H W T V m ∧ Ra_cofinal_d T m ∧
      Dj_stage_d d T V ∧ Dj_cc_d ω d V ∧ Dj_iterable_d k d T V ∧
      ∀ t, M.mem t V → ∃ B B', M.mem B W ∧ Rd_entry_d B B' m ∧ M.MemberSubset B' t := by
  obtain_dep ⟨V,vt,f⟩ := s.move_trace_l Z W
  have co : Ra_cofinal_d T m := by
    intro t tt
    obtain_dep ⟨S,S',_,_,_,_,_,ss,ts⟩ := range t tt
    exact ⟨S,S',ss,ts⟩
  have stage := s.move_stage_l Z src f co dd vt wh
  have base := s.move_base_l Z src f vt kd range
  have complete := s.base_cc_l C dd cc base
  exact ⟨V,vt,f,co,stage,complete,stage.countable_iterable_l C hw complete,base⟩

end Dj_bounded_map_d
end YesMetaZFC.SetTheory.InnerModel
