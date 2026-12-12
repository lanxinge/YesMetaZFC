import YesMetaZFC.Model.SetTheory.LevyReflection
import YesMetaZFC.Model.SetTheory.Internal.HereditaryKP
import YesMetaZFC.SetTheory.HereditaryCover
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # 同时满足 KP 的有限反射层

在原来的见证族中增加一项：对每个 x 选一个使 x 遗传小的基数。
在得到的极限层，秩界和遗传大小界恰好一致。这样可直接在同一个
反射层上作小初等坍塌，不需要不可达基数或外部良基假设。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

private set_predicate Lr_small_d / lr_small_m (x κ) in M using I, Z.1 :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧ Hmem_d(κ,x)⟫

theorem ZFC.lr_hereditary_l {ω : M.Domain} (hw : M.IsOmega ω) (Φ : List Lr_formula) (A : M.Domain) :
    ∃ δ V, V_d I δ V ∧ M.IsLimitOrdinal δ ∧ M.mem ω δ ∧ H_d I δ V ∧ M.mem A V ∧
      ∀ p ∈ Φ, Lr_reflect_d p.2.val V := by
  let φ : UnarySchema 1 := ⟨closedₛ lr_small_m (.bound 1) .newest⟩
  let L := Φ.flatMap (fun p : Lr_formula => @lr_queries_l p.1 p.2.val p.2.property)
  obtain_dep ⟨D, pair⟩ := KP.exists_pair k A ω
  obtain_dep ⟨δ, V, hv, lim, dv, closed⟩ := ZF.lr_closed_layer_l I Z hw (⟨1, φ⟩ :: L) D
  have tr := v_transitive_l I hv
  have wδ := ZF.v_ordinal_height_l Z hv (hw.isOrdinal k) (tr D dv ω ((pair ω).mpr (.inr rfl)))
  have small x (xv : M.mem x V) : ∃ κ, M.mem κ δ ∧ M.IsCardinal I κ ∧ Hmem_d I κ x := by
    let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
    have read b : φ.denote ρ b ↔ Lr_small_d C x b := readₛ lr_small_sat_l C ..
    obtain_dep ⟨χ, H, reg, _, hh, xh⟩ := ZFC.h_cover_l I C hw x
    obtain_dep ⟨κ, kv, p⟩ := closed ⟨1, φ⟩ (List.mem_cons_self ..) ρ (fun _ => xv)
      ⟨χ, (read χ).mpr ⟨reg.isCardinal, (hh x).mp xh⟩⟩
    obtain ⟨kc, low⟩ := (read κ).mp p
    exact ⟨κ, ZF.v_ordinal_height_l Z hv kc.1 kv, kc, low⟩
  refine ⟨δ, V, hv, lim, wδ, fun x => ⟨?_, ?_⟩, tr D dv A ((pair A).mpr (.inl rfl)), ?_⟩
  · intro xv
    obtain_dep ⟨κ, kd, _, T, μ, tc, mk, size⟩ := small x xv
    exact ⟨T, μ, tc, lim.1.transitive κ kd μ mk, size⟩
  · rintro ⟨T, μ, tc, md, size⟩
    obtain_dep ⟨κ, kd, kc, S, ν, sc, nk, bound⟩ := small μ (ZF.v_ordinal_mem_l I Z hv md)
    obtain_dep ⟨U, hu⟩ := ZF.v_exists_l I Z kc.1
    have mk := ZF.v_ordinal_height_l Z hu (lim.1.mem md)
      (ZF.rk_transitive_bound_l I Z sc.1 kc nk bound hu μ sc.2.1)
    exact ZF.v_mono_l I Z hu hv (lim.1.transitive κ kd)
      x (ZF.rk_transitive_bound_l I Z tc.1 kc mk size hu x tc.2.1)
  · intro p hp ρ params
    exact lr_reflect_core_l p.2.val p.2.property
      (fun r hr => closed r (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, hr⟩)))
      ρ (ρ.push V) .newest (fun i => .bound i.succ) rfl (fun _ => rfl) params

end YesMetaZFC.SetTheory
