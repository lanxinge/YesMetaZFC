import YesMetaZFC.SetTheory.Stationary.CaptureStationary

/-! # SH14 的实际有界塔条件

ρ 以下的内部递增 Woodin 列产生支撑 P(Vρ) 上的同一个平稳捕获条件。
上方高度 m 在这一构造中只需为高于 ρ 的极限序数；可测性留给后续上方泛型和模型构造。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- SH14：同一个真实条件同时捕获全部低塔，并与第一低塔的每个条件相容。 -/
theorem sh14_condition_l {ω η L o δ V ρ K m W : M.Domain}
    (hω : M.IsOmega ω) (fn : M.IsSetFunctionFromTo 𝕀 η ω L)
    (woodin : ∀ i δ, Rd_entry_d i δ η → Woodin_d 𝕀 δ)
    (increasing : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    (empty : ∀ x, ¬ M.mem x o) (eδ : Rd_entry_d o δ η) (rank : V_d 𝕀 δ V)
    (limitρ : M.IsLimitOrdinal ρ) (rankρ : V_d 𝕀 ρ K)
    (bound : ∀ i ε, Rd_entry_d i ε η → M.mem ε ρ)
    (limitm : M.IsLimitOrdinal m) (rankm : V_d 𝕀 m W) (hρm : M.mem ρ m) :
    ∃ U a, M.IsPowerSetOf U K ∧ Ct_cond_d 𝕀 ω W a ∧ M.IsUnionOf U a ∧
      (∀ X, M.mem X a ↔ Sh14_d 𝕀 ω η U X) ∧
      ∀ b, Ct_cond_d 𝕀 ω V b → ∃ c, Ct_cond_d 𝕀 ω W c ∧
        Ft_le_d (M := M) c a ∧ Ft_le_d (M := M) c b := by
  obtain_dep ⟨U,power⟩ := ZF.exists_powerSet Z₀ K
  have first := woodin o δ eδ
  obtain_dep ⟨ω',_,hw',hwδ,_,_,_,_⟩ := first
  have eqω := Z₀.1.eq_of_same_members ω' ω (fun x => ⟨hw'.2 ω hω.1 x,hω.2 ω' hw'.1 x⟩)
  have hwρ := limitρ.1.transitive δ (bound o δ eδ) ω (eqω ▸ hwδ)
  have hη : M.mem η U := (power η).mpr (by
    intro p hp
    obtain_dep ⟨i,hi,ε,_,pair⟩ := (fn0_of_function_l (ZF.modelsKP Z₀) fn).1 p hp
    have edge : Rd_entry_d i ε η := ⟨p,pair,hp⟩
    have hiK := ZF.v_ordinal_mem_l 𝕀 Z₀ rankρ (limitρ.1.transitive ω hwρ i hi)
    have hεK := ZF.v_ordinal_mem_l 𝕀 Z₀ rankρ (bound i ε edge)
    obtain_dep ⟨q,hq,pair'⟩ := (sc_v_algebra_l hZFC limitρ rankρ).kpair_l hiK hεK
    exact kpair_unique_l M Z₀.1 pair' pair ▸ hq)
  have cover i ε V' (edge : Rd_entry_d i ε η) (rank' : V_d 𝕀 ε V') : M.MemberSubset V' U := by
    have hV'K := ZF.v_mem_l 𝕀 Z₀ rank' rankρ (bound i ε edge)
    exact fun x hx => (power x).mpr (v_transitive_l 𝕀 rankρ x (v_transitive_l 𝕀 rankρ V' hV'K x hx))
  obtain_dep ⟨S,a,stationary,read,below⟩ := sh14_stationary_l hZFC hω fn woodin increasing empty eδ rank hη cover
  have hKW := ZF.v_mem_l 𝕀 Z₀ rankρ rankm hρm
  have hUW := v_power_mem_l 𝕀 rankm limitm hKW power
  obtain_dep ⟨P,powU⟩ := ZF.exists_powerSet Z₀ U
  have hPW := v_power_mem_l 𝕀 rankm limitm hUW powU
  have lift {T c} (stat : Cs_stationary_d 𝕀 ω U T c) : Ct_cond_d 𝕀 ω W c :=
    ⟨⟨v_subset_mem_l 𝕀 rankm hPW (fun X hX => (powU X).mpr (stat.1.2.1 X hX)),
      U,T,stat.1.union_l 𝕀 Z₀ hω,stat.1⟩,stat.2⟩
  refine_pack ⟨U,a,power,lift stationary,stationary.1.union_l 𝕀 Z₀ hω,read,fun b hb => ?_⟩
  obtain_dep ⟨T,c,stat,sub,cb⟩ := below b hb
  exact ⟨c,lift stat,⟨U,U,stat.1.union_l 𝕀 Z₀ hω,stationary.1.union_l 𝕀 Z₀ hω,
    (fun _ h => h),fun X hX => ⟨X,sub X hX,fun x => ⟨fun hx => ⟨hx,stat.1.2.1 X hX x hx⟩,And.left⟩⟩⟩,cb⟩

end YesMetaZFC.SetTheory.Stationary
