import YesMetaZFC.SetTheory.LargeCardinal.Extender.SetCode
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch

/-! # 两张图在 κ 值代表函数上相同

给函数值追加一个坐标，得到有限 κ 幂的源子集。两图搬运同一编码，
再由有界解码方程恢复同一函数图；不另假设代表函数的像一致。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Ea_maps_d.function_l {ω κ κ' K K₀ X R Y S N R₀ N' R₁ c d b b' π σ n D f f'}
    (maps : Ea_maps_d ω κ X π σ) (source : Ep_source_d I ω κ K X R)
    (owner : Ep_source_d I ω κ K₀ N R₀) (hY : M.TransitiveSet Y) (hN' : M.TransitiveSet N')
    (hm : Smem_d I c X R) (hn : Smem_d I d Y S) (hπ : Smap_d I ω c d X Y π)
    (h₀ : Smem_d I b N R₀) (h₁ : Smem_d I b' N' R₁) (hσ : Smap_d I ω b b' N N' σ)
    (hκπ : Rd_entry_d κ κ' π) (hκσ : Rd_entry_d κ κ' σ)
    (hnω : M.mem n ω) (space : Ep_space_d κ n D) (hfX : M.mem f X) (fn : Fn0_d D κ f)
    (hff : Rd_entry_d f f' π) : Rd_entry_d f f' σ := by
  have sub : Ea_subset_d ω κ X N := by
    intro n D A hn hd bound hA
    chaseₛ [hπ.1] at A as ⟨A', _, hAA⟩
    exact hσ.1.1.input_mem_of_pairMember (maps n D A A' hn hd hA bound hAA)
  haveₛ hfN := sub.function_l via []
  chaseₛ [hσ.1] at f as ⟨f'', _, hff''⟩
  obtain_dep ⟨m, E, A, hmω, _, hE, hAX, bound, read⟩ := fillₛ ep_function_code_l via [source]
  chaseₛ [hπ.1] at A as ⟨A', _, hAA⟩
  have hAσ := maps m E A A' hmω hE hAX bound hAA
  haveₛ hDX := source.space_mem_l via [hnω]
  chaseₛ [hπ.1] at D as ⟨D', _, hDD⟩
  have hDσ := maps n D D D' hnω space hDX (fun _ h => h) hDD
  have nπ := hπ.natural_l hZF source.omega source.transitive hY hm hn source.omega_mem n hnω
  have nσ := hσ.natural_l hZF source.omega owner.transitive hN' h₀ h₁ owner.omega_mem n hnω
  let φ := set! (x r z u v) ⟪∀ w ∈ u, ∀ y ∈ z, ⌜rd_entry0_m⌝ₚ(w, y, x) ↔ ∃ s ∈ r, w ⊆ s ∧ ⌜rd_entry0_m⌝ₚ(v, y, s)⟫
  have closed : φ.FreeClosed := by closedₛ
  have delta : φ.IsDelta0 := .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (.atom ..) (rd_entry0_delta_l ..)))))
  let ρ := envₛ[f, A, κ, D, n]
  have tr := smap_delta_l I hZF source.omega source.transitive hY hm hn hπ φ closed delta ρ
    { envₛ[f', A', κ', D', n] with free := fun _ => n } (by rowₛ)
  have tr' := smap_delta_l I hZF source.omega owner.transitive hN' h₀ h₁ hσ φ closed delta ρ
    { envₛ[f'', A', κ', D', n] with free := fun _ => n } (by rowₛ)
  simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_subset_iff, rd_entry0_sat_l hZF.1] at tr tr'
  have spec t (ht : M.mem t D) x (hx : M.mem x κ) : Rd_entry_d t x f ↔
      ∃ s, M.mem s A ∧ M.MemberSubset t s ∧ Rd_entry_d n x s :=
    (read t x).trans ⟨fun h => h.2.2, fun h => ⟨ht, hx, h⟩⟩
  have decode := tr.mp spec
  have decode' := tr'.mp spec
  have fn' := (hπ.function_l hZF source.omega source.transitive hY hm hn hDD hκπ hff).mp fn
  have fn'' := (hσ.function_l hZF source.omega owner.transitive hN' h₀ h₁ hDσ hκσ hff'').mp fn
  have eq : f' = f'' := fn'.ext_l hZF.1 fn'' (fun t ht => by
    chaseₛ [fn'] at t as ⟨x, hx, htx⟩
    exact ⟨x, htx, (decode' t ht x hx).mpr ((decode t ht x hx).mp htx)⟩)
  balance [eq.symm]

/-- 两图搬运相同的成员编码，故在有限 κ 幂子集值函数上也相同。 -/
theoremₛ Ea_maps_d.set_function_l {ω κ κ' K K₀ X R Y S N R₀ N' R₁ c d b b' π σ n m D E f f'}
    (maps source owner hY hN' hm hn hπ h₀ h₁ hσ hκπ hκσ hnω) (hmω : M.mem m ω) (hd : Ep_space_d κ n D) (he : Ep_space_d κ m E)
    (hfX) (fn : Fn0_d D X f) (bound : ∀ t B, Rd_entry_d t B f → M.MemberSubset B E)
    (hff) : Rd_entry_d f f' σ := by
  have sub : Ea_subset_d ω κ X N := by
    intro n D A hn hd bound hA
    chaseₛ [hπ.1] at A as ⟨A', _, hAA⟩
    exact hσ.1.1.input_mem_of_pairMember (maps n D A A' hn hd hA bound hAA)
  haveₛ hfN := sub.set_function_l via []
  chaseₛ [hσ.1] at f as ⟨f'', _, hff''⟩
  obtain_dep ⟨l, q, r, H, A, hl, hq, hr, hH, hAX, hs, read⟩ :=
    (fillₛ ep_set_function_code_l via [])
  chaseₛ [hπ.1] at A as ⟨A', _, hAA⟩
  have hAσ := maps l H A A' hl hH hAX hs hAA
  have hDX := source.space_mem_l hZF hnω hd
  have hEX := source.space_mem_l hZF hmω he
  chaseₛ [hπ.1] at D as ⟨D', _, hDD⟩
  chaseₛ [hπ.1] at E as ⟨E', _, hEE⟩
  have hDσ := maps n D D D' hnω hd hDX (fun _ h => h) hDD
  have hEσ := maps m E E E' hmω he hEX (fun _ h => h) hEE
  have natπ := hπ.natural_l hZF source.omega source.transitive hY hm hn source.omega_mem
  have natσ := hσ.natural_l hZF source.omega owner.transitive hN' h₀ h₁ owner.omega_mem
  have finite k g (hk : M.mem k ω) (hg : Fn0_d k ω g) : M.mem g X ∧ M.mem g N := by
    have fk := fn0_function_l (ZF.modelsKP hZF) (hg.mono_target_l source.below)
    exact ⟨source.transitive K source.finite.mem_l g (((source.finite_l (ZF.modelsKP hZF)) g).mpr ⟨k, hk, fk⟩),
      owner.transitive K₀ owner.finite.mem_l g (((owner.finite_l (ZF.modelsKP hZF)) g).mpr ⟨k, hk, fk⟩)⟩
  have qω := hq.mono_target_l (source.omega.transitive (ZF.modelsKP hZF) l hl)
  have rω := hr.mono_target_l (source.omega.transitive (ZF.modelsKP hZF) l hl)
  haveₛ qπ := hπ.finite_fixed_l via [source.omega, source.transitive, source.omega_mem, (finite n q hnω qω).1]
  haveₛ rπ := hπ.finite_fixed_l via [source.omega, source.transitive, source.omega_mem, (finite m r hmω rω).1]
  haveₛ qσ := hσ.finite_fixed_l via [source.omega, owner.transitive, owner.omega_mem, (finite n q hnω qω).2]
  haveₛ rσ := hσ.finite_fixed_l via [source.omega, owner.transitive, owner.omega_mem, (finite m r hmω rω).2]
  -- 外层只量化源内的函数值；比较时不要求两图已在值域集合上一致。
  let φ := set! (y R A κ n m l q r d e) ⟪∀ z ∈ d, ⌜rd_entry0_m⌝ₚ(z, y, R) → y ⊆ e ∧ ∀ x ∈ e, x ∈ y ↔
    ⌜ep_pair_at_m⌝ₚ(κ, n, m, l, q, r, A, z, x)⟫
  have closed : φ.FreeClosed := by closedₛ
  have delta : φ.IsDelta0 := .forallMem _ (.imp (rd_entry0_delta_l ..)
    (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ep_pair_at_delta_l ..)))))
  let ρ := envₛ[f, A, κ, n, m, l, q, r, D, E]
  have tr := hπ.forall_delta_l hZF source.omega source.transitive hY hm hn φ closed delta ρ
    { envₛ[f', A', κ', n, m, l, q, r, D', E'] with free := fun _ => E' } (by rowₛ)
  have tr' := hσ.forall_delta_l hZF source.omega owner.transitive hN' h₀ h₁ φ closed delta ρ
    { envₛ[f'', A', κ', n, m, l, q, r, D', E'] with free := fun _ => E' } (by rowₛ)
  simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_subset_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
    rd_entry0_sat_l hZF.1, ep_pair_at_sat_l hZF.1] at tr tr'
  have decode := tr.mp (fun B _ t _ htB => ⟨bound t B htB, fun x _ => read t B htB x⟩)
  have decode' := tr'.mp (fun B _ t _ htB => ⟨bound t B htB, fun x _ => read t B htB x⟩)
  have fn' := (hπ.sfun_l hZF source.omega source.transitive hY hm hn hDD hff
    (source.function_l hZF hfX fn)).function_l hY
  have fnN := fn.retarget_l (fun t B htB => (rd_entry_transitive_l owner.transitive hfN htB).2)
  have fn'' := (hσ.sfun_l hZF source.omega owner.transitive hN' h₀ h₁ hDσ hff''
    (owner.function_l hZF hfN fnN)).function_l hN'
  have eq : f' = f'' := fn'.ext_l hZF.1 fn'' (fun t ht => by
    chaseₛ [fn'] at t as ⟨B, hB, htB⟩
    chaseₛ [fn''] at t as ⟨C, hC, htC⟩
    obtain_dep ⟨bB, dB⟩ := decode B hB t ht htB
    obtain_dep ⟨bC, dC⟩ := decode' C hC t ht htC
    have eq := hZF.1.eq_of_same_members B C fun x =>
      ⟨fun hx => (dC x (bB x hx)).mpr ((dB x (bB x hx)).mp hx),
        fun hx => (dB x (bC x hx)).mpr ((dC x (bC x hx)).mp hx)⟩
    balance [eq.symm])
  balance [eq.symm]

end YesMetaZFC.SetTheory.LargeCardinal
