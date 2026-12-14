import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffInaccessible
import YesMetaZFC.SetTheory.InaccessibleEnumeration

/-! # 不可达临界点处的 K 秩层有界刻画

用小序数枚举传递容器。正向的见证全在秩层内，反向则允许从任意 K 集合取见证。
两个方向都是有界公式，适用于只给出有界初等性的过渡箭头。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ L B T i f : M.Domain}

section
variable (e : Extensional M)
set_predicate Dj_container_d / dj_container_m (T i f) in M using e :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ Fn0_d(i,T,f) ∧ ∀ x ∈ T, ∃ j ∈ i, rd_entry0_sat_l(j,x,f)⟫

set_predicate Dj_rank_inside_d / dj_rank_inside_m (κ L) in M using e :=
  ⟪∀ x ∈ L, ∃ T ∈ L, ∃ i ∈ κ, ∃ f ∈ L, x ∈ T ∧ Dj_container_d(T,i,f)⟫

set_predicate Dj_rank_outside_d / dj_rank_outside_m (κ L B) in M using e :=
  ⟪∀ T ∈ B, ∀ i ∈ κ, ∀ f ∈ B, Dj_container_d(T,i,f) → T ⊆ L⟫
end

theoremₛ dj_container_delta_l {n} (T i f : Term n) : (dj_container_m T i f).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (fn0_delta_l ..)
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))))

theoremₛ dj_rank_inside_delta_l {n} (κ L : Term n) : (dj_rank_inside_m κ L).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (.mem ..) (dj_container_delta_l ..)))))

theoremₛ dj_rank_outside_delta_l {n} (κ L B : Term n) : (dj_rank_outside_m κ L B).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (dj_container_delta_l ..) (.atom ..))))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

theoremₛ dj_rank_inside_l (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (strong : M.IsStrongLimitCardinal I κ) (rank : V_d I κ L) : Dj_rank_inside_d κ L := by
  intro x xl
  obtain_dep ⟨α, T, ak, rt, xt⟩ := (ZF.v_limit_mem_l I Z rank reg.isLimitOrdinal.2.2 x).mp xl
  obtain_dep ⟨u, uk, _, bound⟩ := ZFC.inaccessible_level_small_l I C hw wk reg strong ak rt
  obtain_dep ⟨a, card, f, bij⟩ := ZFC.cardinal_rep_l I C T
  have small := ZF.exists_compositionInjection Z I bij.1 bound
  have lt : M.mem a κ := by
    rcases KP.ordinal_trichotomy_l k card.1 reg.isCardinal.1 with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal uk (eq ▸ small)).elim
    · exact lt
    · obtainₛ _, inc := ⟪κ ↪ a⟫ using I via (card.1.transitive κ gt)
      obtain_dep ⟨_, g⟩ := small
      exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal uk (ZF.exists_compositionInjection Z I inc g)).elim
  have tl := ZF.v_mem_l I Z rt rank ak
  obtainₛ Q, sq := ⟪a ×ₖ T⟫
  have ql := ZF.v_product_mem_l I Z rank reg.isLimitOrdinal (ZF.v_ordinal_mem_l I Z rank lt) tl sq
  have fl := v_subset_mem_l I rank ql (B := f) (by
    intro p pf
    obtain_dep ⟨i, j, tag⟩ := bij.1.1.1.1 p pf
    have ij : Rd_entry_d i j f := ⟨p, tag, pf⟩
    exact (sq p).mpr ⟨i, bij.1.1.input_mem_of_pairMember ij, j, bij.1.1.output_mem_of_pairMember ij, tag⟩)
  exact ⟨T, tl, a, lt, f, fl, xt, v_transitive_l I rt, fn0_of_function_l k bij.1.1, bij.2⟩

local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)

theoremₛ dj_rank_test_l {r R} (wr : M.mem ω r.val) (reg : D.IsRegularCardinal J r)
    (strong : D.IsStrongLimitCardinal J r) (rank : V_d J r R) :
    Dj_rank_inside_d r.val R.val ∧ ∀ B, Dj_core_d k ω B → Dj_rank_outside_d r.val R.val B := by
  have im := dj_core_inner_l Z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have wo : D.mem o r := Eq.mpr (congrArg (fun z => M.mem z r.val) eq) wr
  have cm := dj_core_zfc_l C hw
  have hh := ZFC.inaccessible_hereditary_l J cm ho wo reg strong rank
  have inside := dj_rank_inside_l cm ho wo reg strong rank
  let φ := dj_rank_inside_m (.newest : Term 2) (.bound 1)
  let ρ : Env D 2 := ⟨Fin.cases r (fun _ => R), fun _ => r⟩
  have raw := delta0_image_l e im.inj im.full (φ := φ) (dj_rank_inside_delta_l ..) ρ
  refine ⟨(dj_rank_inside_sat_l Z.1 (image_env_l (M := D) (N := M) e ρ) .newest (.bound 1)).mp
    (raw.mp ((dj_rank_inside_sat_l W.1 ρ .newest (.bound 1)).mpr inside)), ?_⟩
  intro B cb
  let b : D.Domain := ⟨B, cb⟩
  have outside : Dj_rank_outside_d r R b := by
    intro T _ i ir f _ box x xt
    have fn := fn0_function_l l box.2.1
    have ran : D.IsRangeOf J T f := fun y =>
      ⟨fun yt => (box.2.2 y yt).imp fun _ q => q.2, fun ⟨_, iy⟩ => fn.output_mem_of_pairMember iy⟩
    exact (hh x).mpr (ZF.hmem_of_transitive_l J W box.1 xt ir (ZF.range_size_l J W
      (reg.isCardinal.1.mem ir) (ZF.exists_inclusionInjection W J (fun _ p => p)) fn ran))
  let ψ := dj_rank_outside_m (.newest : Term 3) (.bound 1) (.bound 2)
  let η : Env D 3 := ⟨Fin.cases r (Fin.cases R (fun _ => b)), fun _ => r⟩
  have out := delta0_image_l e im.inj im.full (φ := ψ) (dj_rank_outside_delta_l ..) η
  exact (dj_rank_outside_sat_l Z.1 (image_env_l (M := D) (N := M) e η) .newest (.bound 1) (.bound 2)).mp
    (out.mp ((dj_rank_outside_sat_l W.1 η .newest (.bound 1) (.bound 2)).mpr outside))

end YesMetaZFC.SetTheory.InnerModel
