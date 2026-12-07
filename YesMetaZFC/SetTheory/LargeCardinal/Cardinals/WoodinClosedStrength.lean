import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OmegaClosed
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer

/-! # 武丁强超幂的同一目标可数闭性 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 局部源与同一传递目标之间的强嵌入，目标对背景中的内部 ω 序列封闭。 -/
structure Wd_closed_strength_d (hZF : M.Models ZF) (ω κ L X R A V N S B i κ' : M.Domain) : Prop where
  models : let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ c d, Smem_d I c X R ∧ Smem_d I d N S ∧ Smap_d I ω c d X N i ∧
      Zc_model_d I ω c X R ∧ Zc_model_d I ω d N S
  transitive : M.TransitiveSet N
  omega_mem : M.mem ω N
  embedding : Spred_emb_d (kp_pair_l (ZF.modelsKP hZF)) ω X A N B i
  critical : Wd_crit_d (kp_pair_l (ZF.modelsKP hZF)) X i κ κ'
  above : M.MemberSubset L κ'
  cover : M.MemberSubset V N
  agreement : ∀ x, M.mem x V → (M.mem x A ↔ M.mem x B)
  closed : Sc_omega_closed_d (kp_pair_l (ZF.modelsKP hZF)) ω N S
  bounded : M.MemberSubset N X

/-- 传递载体的隶属嵌入不会降低集合秩。归纳只读取地面中的实际图。 -/
private theorem wd_factor_rank_l (Z : M.Models ZF) {N Y k : M.Domain}
    (tr : M.TransitiveSet N) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) k N Y)
    (mem : ∀ a b s t, Rd_entry_d a s k → Rd_entry_d b t k → M.mem a b → M.mem s t) :
    ∀ a b α β, Rd_entry_d a b k → Rk_d (kp_pair_l (ZF.modelsKP Z)) a α →
      Rk_d (kp_pair_l (ZF.modelsKP Z)) b β → M.MemberSubset α β := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let ρ : Env M 1 := ⟨fun _ => k,fun _ => k⟩
  let φ : UnarySchema 1 := {
    code := closedₛ .forallE (.forallE (.forallE
      (.imp (rd_entry0_m (.bound 2) (.bound 3) (.bound 4))
        (.imp (rk_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1))
          (.imp (rk_m (𝒞 := kpair_convention_l) (.bound 3) .newest) (Formula.subset (.bound 1) .newest)))))) }
  have sat b : φ.denote ρ b ↔ ∀ a α β, Rd_entry_d a b k → Rk_d I a α → Rk_d I b β → M.MemberSubset α β := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,rk_sat_l I Z.1,Formula.satisfies_subset_iff]
    rfl
  have all b := (sat b).mp (check_ind_l M Z φ ρ (fun y ih => (sat y).mpr (by
    intro x α β xy ra rb
    have rY := rb
    obtain_dep ⟨V,rV,_,_⟩ := rY
    obtain_dep ⟨_,_,_,least⟩ := ra
    apply least β V rV
    intro s sx
    obtain_dep ⟨t,_,st⟩ := fn.2.2 s (tr x (fn.input_mem_of_pairMember xy) s sx)
    have ty := mem s x t y st xy sx
    obtain ⟨α',rα⟩ := ZF.rk_exists_l I Z s
    obtain ⟨β',rβ⟩ := ZF.rk_exists_l I Z t
    have ββ := ZF.rk_member_l I Z rβ rb ty
    have sub := (sat t).mp (ih t ty) s α' β' st rα rβ
    apply (ZF.rk_mem_l I Z rα rV).mpr
    have ord := (v_ordinal_l I rV).mem ββ
    rcases ordinal_subset_cases_l (ZF.modelsKP Z) rα.ordinal ord sub with eq | lt
    · exact eq.symm ▸ ββ
    · exact (v_ordinal_l I rV).transitive β' ββ α' lt)) b)
  exact fun a b => all b a

theorem Wd_closed_strength_d.source {hZF : M.Models ZF} {ω κ L X R A V N S B i κ' : M.Domain}
    (h : Wd_closed_strength_d hZF ω κ L X R A V N S B i κ') :
    ∃ c, Smem_d (kp_pair_l (ZF.modelsKP hZF)) c X R := by
  obtain_dep ⟨c, _, hc, _⟩ := h.models
  exact ⟨c, hc⟩

theorem Wd_closed_strength_d.target {hZF : M.Models ZF} {ω κ L X R A V N S B i κ' : M.Domain}
    (h : Wd_closed_strength_d hZF ω κ L X R A V N S B i κ') :
    ∃ d, Smem_d (kp_pair_l (ZF.modelsKP hZF)) d N S := by
  obtain_dep ⟨_, d, _, hd, _⟩ := h.models
  exact ⟨d, hd⟩

/-- 对每个谓词固定临界点，再按强度界选同一实际强超幂及其闭性。 -/
theorem woodin_closed_strength_l (hZFC : M.Models ZFC) {δ : M.Domain}
    (hd : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ ω X, M.IsOmega ω ∧ V_d I δ X ∧ ∀ A, M.MemberSubset A X → ∃ κ, M.mem κ δ ∧
      ∀ ν, M.mem ν δ → ∃ L R V N S B i κ', M.mem L δ ∧ M.mem κ L ∧ M.mem ν L ∧
        M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧ V_d I L V ∧
        Wd_closed_strength_d hZF ω κ L X R A V N S B i κ' := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨ω, X, hω, hX, all⟩ := woodin_rank_strength_l hZFC hd
  obtain_dep ⟨ω₀, _, hω₀, hωδ, hδ, sδ, _⟩ := hd
  have eq := hZF.1.eq_of_same_members ω₀ ω (fun x => ⟨hω₀.2 ω hω.1 x, hω.2 ω₀ hω₀.1 x⟩)
  subst ω₀
  refine ⟨ω, X, hω, hX, fun A hA => ?_⟩
  obtain_dep ⟨κ, hκ, family⟩ := all A hA
  refine ⟨κ, hκ, fun ν hν => ?_⟩
  obtain_dep ⟨L, K, F, R, V, Y, j, hL, hκL, hνL, hωL, rL, sL, hV, _, source, strong⟩ := family ν hν
  obtain_dep ⟨J, O, Z, D, p, T, U, q, c, C, W, sys, lim, model, _, _, _, _, strength, exactStrength, _, card, loc,hYX⟩ := strong
  obtain_dep ⟨b, d, N, S, B, i, k, κ', hm, hn, hN, hi, emb, crit, bound, cover, _, kinj, kmem, _, _, _, _, agree, realizer, _⟩ :=
    strength
  obtain_dep ⟨u, e, hu, constants, collapse, bij, he, comp⟩ := realizer
  -- 将强性证书的同一商塌缩和求值图读作实际超幂。
  have ultra : It_ultra_d I ω κ L F b d i :=
    ⟨X, R, N, S, J, O, Z, D, p, T, U, q, c, C, W, u, e, hm, hn, sys, lim, model,
      collapse, bij, he, hu, constants, hi, hi.1.1.1.1, fun x y => (comp x y).trans
        ⟨And.right, fun ⟨E, hxE, hEy⟩ => ⟨hu.1.1.input_mem_of_pairMember hxE, E, hxE, hEy⟩⟩⟩
  have closed := sc_v_omega_closed_l hZF hω hδ hωδ hX source.omega_mem hm
  have bounded := sc_v_bounded_omega_closed_l (ZF.modelsKP hZF) hω hδ.isLimitOrdinal hX source.omega_mem hm
  have power := sc_v_power_l (ZF.modelsKP hZF) hδ.isLimitOrdinal hX
  have closeN := ultra.closed_l hZFC source source (fun _ _ _ _ _ _ => Iff.rfl) closed bounded
    (sc_v_hierarchy_l hZF hδ.isLimitOrdinal hX) power power
    (sc_v_cover_l hZF hX) (sc_regular_bound_l hZF rL hωL X)
    (sc_v_rank_size_l hZFC hω hδ.isLimitOrdinal hX card) rL.isLimitOrdinal loc exactStrength hm hn
  -- 不可达源的完整理论沿同一商塌缩图传输。
  obtain_dep ⟨a, Q, ha, zX⟩ := zc_inaccessible_l hZFC hω hωδ hδ sδ hX
  obtain ⟨rfl, rfl⟩ := smem_unique_l I hZF.1 ha hm
  have zN := zX.map_l hZF hω hn.1 hi
  have boundedN x (xN : M.mem x N) : M.mem x X := by
    obtain_dep ⟨y,yY,xy⟩ := kinj.1.2.2 x xN
    obtain ⟨α,ra⟩ := ZF.rk_exists_l I hZF x
    obtain ⟨β,rb⟩ := ZF.rk_exists_l I hZF y
    have βδ := (ZF.rk_mem_l I hZF rb hX).mp (hYX y yY)
    have sub := wd_factor_rank_l hZF hN kinj.1 (fun _ _ _ _ a b => (kmem _ _ _ _ a b).mp) x y α β xy ra rb
    apply (ZF.rk_mem_l I hZF ra hX).mpr
    rcases ordinal_subset_cases_l (ZF.modelsKP hZF) ra.ordinal rb.ordinal sub with eq | lt
    · exact eq.symm ▸ βδ
    · exact hδ.isCardinal.1.transitive β βδ α lt
  exact_pack ⟨L, Q, V, N, S, B, i, κ', hL, hκL, hνL, rL, sL, hV,
    ⟨⟨a, d, hm, hn, hi, zX, zN⟩, hN, cover ω (ZF.v_ordinal_mem_l I hZF hV hωL),
      emb, crit, bound, cover, agree, closeN, boundedN⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
