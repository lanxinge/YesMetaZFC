import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinClosedStrength
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # 武丁强超幂内回收背景可数子集 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {hZF : M.Models ZF}
local_alias "K" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l K

/-- 背景可数子集及其实际编号图皆属于同一强超幂。 -/
theorem Wd_closed_strength_d.countable_l {ω κ L X R A V N S B i κ' Y : M.Domain}
    (h : Wd_closed_strength_d hZF ω κ L X R A V N S B i κ')
    (hω : M.IsOmega ω) (sub : M.MemberSubset Y N) (small : M.IsAtMostCountable I ω Y) :
    M.mem Y N ∧ ∃ g, M.mem g N ∧ M.IsSetInjectionFromTo I g Y ω := by
  obtain_dep ⟨_, d, _, hn, _, _, zN⟩ := h.models
  let nn : Nonempty {x // M.mem x N} := ⟨⟨ω, h.omega_mem⟩⟩
  let 𝒩 := rt_model_l N nn
  let hN := ZFC.models_zf_l (zN.membership_l I hZF hω hn nn)
  let J := kp_pair_l (ZF.modelsKP hN)
  let Ω : 𝒩.Domain := ⟨ω, h.omega_mem⟩
  have ord := hω.isOrdinal K
  have num := rt_ordinal_l h.transitive nn Ω ord
  by_cases ne : ∃ y, M.mem y Y
  · obtain_dep ⟨y, hy⟩ := ne
    obtain_dep ⟨g, inj⟩ := small
    -- 用 y 填补原编号像外的点，得到 ω 上的总枚举。
    obtain_dep ⟨f, fn, retract⟩ := ZF.injection_retract_l I hZF inj (fun _ hx => hx) hy
    obtain_dep ⟨hf, C, hC, cf⟩ := (sc_omega_closed_mem_l K hω h.transitive hn h.omega_mem).mp h.closed f
      ((fn0_of_function_l K fn).mono_target_l sub)
    let F : 𝒩.Domain := ⟨f, hf⟩
    let C' : 𝒩.Domain := ⟨C, hC⟩
    have entry := rt_entry_l h.transitive nn hZF.1
    have rfn := fn0_function_l (ZF.modelsKP hN) ((rt_fn_l h.transitive nn hZF.1 Ω C' F).mpr cf)
    obtain_dep ⟨D, range⟩ := ZF.exists_range_of_setFunction hN J rfn.1 rfn.2.1
    -- 传递性回收值域见证的全部坐标，故内外值域相同。
    have eq : D.val = Y := hZF.1.eq_of_same_members D.val Y (fun x => by
      constructor
      · intro hx
        obtain_dep ⟨n, e⟩ := (range ⟨x, h.transitive D.val D.property x hx⟩).mp hx
        exact fn.output_mem_of_pairMember ((entry _ _ F).mp e)
      · intro hx
        obtain_dep ⟨n, hn', e⟩ := inj.1.2.2 x hx
        exact (range ⟨x, sub x hx⟩).mpr
          ⟨⟨n, h.transitive ω h.omega_mem n hn'⟩, (entry _ _ F).mpr (retract x n e)⟩)
    have rf : 𝒩.IsSetFunctionFromTo J F Ω D := ⟨rfn.1, rfn.2.1, fun n hn' =>
      (rfn.2.2 n hn').imp fun x hx => ⟨(range x).mpr ⟨n, hx.2⟩, hx.2⟩⟩
    have surj : 𝒩.IsSetSurjectiveOnto J F Ω D := fun x hx =>
      ((range x).mp hx).imp fun n e => ⟨rf.input_mem_of_pairMember e, e⟩
    obtain_dep ⟨a, ia, _⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal hN J num rf surj
    have algebra := (zN.theory_l hZF hω).algebra_l I K h.transitive hn
    have ai := (rt_injection_l h.transitive nn hZF.1 (KP.exists_pair K) algebra.pair a D Ω).mp ia
    exact ⟨eq ▸ D.property, a.val, a.property, eq ▸ ai⟩
  · obtain_dep ⟨e, he, heω⟩ := hω.1.1
    have eq : e = Y := hZF.1.eq_of_same_members e Y (fun x =>
      ⟨fun hx => (he x hx).elim, fun hx => (ne ⟨x, hx⟩).elim⟩)
    have heN := h.transitive ω h.omega_mem e heω
    have fn : Fn0_d e ω e := ⟨fun p hp => (he p hp).elim, fun x hx => (he x hx).elim,
      fun x hx => (he x hx).elim⟩
    have inj : M.IsSetInjectionFromTo I e e ω := ⟨fn0_function_l K fn,
      fun _ _ _ ⟨p, _, hp⟩ => (he p hp).elim⟩
    exact ⟨eq ▸ heN, e, heN, eq ▸ inj⟩

end YesMetaZFC.SetTheory.LargeCardinal
