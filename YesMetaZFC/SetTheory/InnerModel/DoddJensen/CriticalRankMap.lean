import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalRank

/-! # 共尾过渡图搬运不可达秩层

由共尾性取一个传递的像界，放入整个目标秩层。反向刻画只需在
这一个像界里应用，因此无需假设原图保持无界量词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ X Y V U j R S : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

private theoremₛ Dj_rank_inside_d.sub_l (inside : Dj_rank_inside_d κ R)
    (outside : Dj_rank_outside_d κ S R) : M.MemberSubset R S := by
  intro x xr
  obtain_dep ⟨T, tr, i, ik, f, fr, xt, box⟩ := inside x xr
  exact outside T tr i ik f fr box x xt

theoremₛ Dj_base_d.rank_l (p : Dj_base_d k κ X U δ Y V j) (ly : Ra_level_d V Y) (co : Ra_cofinal_d Y j)
    (rx : M.mem R X) (sy : M.mem S Y)
    (ir : Dj_rank_inside_d κ R) (is' : Dj_rank_inside_d δ S)
    (sl : ∀ B, M.mem B X → Dj_rank_outside_d κ R B)
    (tl : ∀ B, M.mem B Y → Dj_rank_outside_d δ S B) : Rd_entry_d R S j := by
  obtain_dep ⟨A, ay, ra⟩ := (p.inject_l Z).1.2.2 R rx
  let φ := dj_rank_inside_m (.newest : Term 2) (.bound 1)
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have sat a b : Formula.satisfies (ρ a b) φ ↔ Dj_rank_inside_d a b := dj_rank_inside_sat_l Z.1 ..
  have first := p.delta_l Z (p := φ) (dj_rank_inside_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ κ R) (ρ δ A) (Fin.cases p.move (fun _ => ra))
  have sub := ((sat δ A).mp (first.mp ((sat κ R).mpr ir))).sub_l (tl A ay)
  obtain_dep ⟨_, _, _, _, src, dst, m⟩ := p.graph
  obtain_dep ⟨_, _, lx⟩ := p.level
  have fin := m.fin_map_l k src dst (ja_value_trans_l K lx) p.trans
  obtain_dep ⟨B, C, bc, _, tr, has⟩ := fin.cover_l Z p.level ly co [S] (by
    intro x hx
    exact (List.mem_singleton.mp hx).symm ▸ sy) ⟨S, sy⟩
  have sc := tr S (has S (List.mem_singleton.mpr rfl))
  let ψ := dj_rank_outside_m (.newest : Term 3) (.bound 1) (.bound 2)
  let η (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (η a b c) ψ ↔ Dj_rank_outside_d a b c := dj_rank_outside_sat_l Z.1 ..
  have second := p.delta_l Z (p := ψ) (dj_rank_outside_delta_l ..) (by simp -implicitDefEqProofs [ψ])
    (η κ R B) (η δ A C) (Fin.cases p.move (Fin.cases ra (fun _ => bc)))
  have all := (read δ A C).mp (second.mp ((read κ R B).mpr (sl B (m.inject.1.input_mem_of_pairMember bc))))
  have other := is'.sub_l (S := A) (fun T ht i hi f hf => all T (sc T ht) i hi f (sc f hf))
  exact Z.1.eq_of_same_members A S (fun x => ⟨sub x, other x⟩) ▸ ra

section
variable (C : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l C
local_alias "D" => dj_core_model_l z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theoremₛ dj_inaccessible_mem_l {d t H L} (wd : M.mem ω d.val) (reg : D.IsRegularCardinal J d)
    (strong : D.IsStrongLimitCardinal J d) (next : D.IsHartogsNumber J t d)
    (hh : H_d J t H) (vl : V_d J d L) : M.mem L.val H.val := by
  have im := dj_core_inner_l z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l (ZF.modelsKP z) Subtype.val im.inj im.full ho hw
  have wo : D.mem o d := Eq.mpr (congrArg (fun x => M.mem x d.val) eq) wd
  have cm := dj_core_zfc_l C hw
  obtain_dep ⟨_, bij⟩ := ZFC.inaccessible_enumeration_l J cm ho wo reg strong vl
  obtain_dep ⟨_, inv⟩ := ZF.exists_inverseBijection W J bij
  have inf : D.IsInfiniteCardinal J o d := ⟨reg.isCardinal, ZF.exists_inclusionInjection W J
    (reg.isCardinal.1.transitive o wo)⟩
  have lim := (ZFC.hartogs_regular_l J cm ho inf next).isLimitOrdinal
  have dt := (next.2 d reg.isCardinal.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  exact (hh L).mpr (ZF.hmem_of_subset_l J W lim (v_transitive_l J vl) (fun _ h => h) dt ⟨_, inv.1⟩)

end

end YesMetaZFC.SetTheory.InnerModel
