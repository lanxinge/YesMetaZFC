import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemReplay
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameRecovery

/-! # 第一核的有限序数名字

把有限程序及根索引合成一个低层记录。由有限序数集恢复该记录后，用同一个
Σ₁ 公式读出根值。因此名字覆盖整个规范 Skolem 壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private noncomputable def pr_sp_desc_m : Formula 1 14 :=
  .conj (pr_cut_m (.bound 8) (.bound 10))
    (pr_base_m (.conj (ra_si_name_m (.bound 10) (.bound 8) (.bound 9) (.bound 12) (.bound 7))
      (rt_tuple0_m (fun j : Fin 4 => .bound ⟨3+j.val, by omega⟩) (.bound 7))))

private theoremₛ pr_sp_desc_delta_l : Pr_delta_d pr_sp_desc_m :=
  .conj (.cut ..) (.pure (.conj (ra_si_name_delta_l ..) (rt_tuple0_delta_l ..)))

private theoremₛ pr_sp_desc_closed_l : pr_sp_desc_m.FreeClosed :=
  ⟨pr_cut_closed_l _ _ rfl rfl, pr_base_closed_l _
    ⟨ra_si_name_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl, rt_tuple0_closed_l _ _ (fun _ => rfl) rfl⟩⟩

private def pr_sp_name_slots_l : Fin 9 → Term 14 := fun j =>
  .bound (([0,1,2,3,4,5,6,11,13] : List (Fin 14)).get j)

private noncomputable def pr_sp_name_run_m : Formula 1 14 :=
  let v := pr_sp_name_slots_l
  pr_sp_replay_body_m (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)

/-- 参数依次为值、有限低序数集和标准参数。 -/
noncomputable def pr_sp_name_m : Formula 1 3 :=
  rt_exists_m 8 (rt_exists_m 3 (.conj pr_sp_desc_m pr_sp_name_run_m))

private theoremₛ pr_sp_closed_conj_l {d} {φ ψ : Formula 1 d} (hφ : φ.FreeClosed) (hψ : ψ.FreeClosed) :
    (.conj φ ψ : Formula 1 d).FreeClosed := ⟨hφ, hψ⟩

theoremₛ pr_sp_name_closed_l : pr_sp_name_m.FreeClosed := by
  unfold pr_sp_name_m
  refine (rt_exists_closed_l _).mpr ((rt_exists_closed_l _).mpr (pr_sp_closed_conj_l pr_sp_desc_closed_l ?_))
  unfold pr_sp_name_run_m
  balance [pr_sp_replay_body_closed_l, Eq.refl]

theoremₛ pr_sp_name_sigma1_l : Pr_sigma1_d pr_sp_name_m :=
  ((Pr_sigma1_d.bounded (.conj pr_sp_desc_delta_l (pr_sp_replay_body_delta_l ..))).rt_exists_l (n := 3)).rt_exists_l
    (n := 8)

private def pr_sp_name_env_l {N : Structure.{u}} (ρ : Env N 3) (v : Fin 4 → N.Domain) : Env N 6 :=
  ⟨fun j => [ρ.bound 0, v 0, v 1, v 2, v 3, ρ.bound 2].get j, ρ.free⟩

private theoremₛ pr_sp_name_read_l (Z : M.Models ZF) {ω A B α C c S T W z}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B S) (same : ∀ u, M.mem u C → (M.mem u A ↔ M.mem u B))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hs.1.2.1) 3)
    (v : Fin 4 → {y // M.mem y C}) (tC : M.mem T C) (wC : M.mem W C)
    (code : Ra_si_name_d B T W (ρ.bound 1).val z) (data : Rt_tuple_d (fun j => (v j).val) z) :
    Formula.satisfies ρ pr_sp_name_m ↔ Formula.satisfies (pr_sp_name_env_l ρ v) pr_sp_replay_m := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let tr := ja_value_trans_l K hC
  let f (a : Fin 8 → {y // M.mem y C}) (j : Fin 4) := a ⟨j.val, by omega⟩
  let ξ (a : Fin 8 → {y // M.mem y C}) (b : Fin 3 → {y // M.mem y C}) := rt_push_d (rt_push_d ρ 8 a) 3 b
  have desc a b : Formula.satisfies (ξ a b) pr_sp_desc_m ↔ Ra_cut_d B (a 5).val (a 7).val ∧
      Ra_si_name_d (a 7).val (a 5).val (a 6).val (ρ.bound 1).val (a 4).val ∧
      Rt_tuple_d (fun j => (f a j).val) (a 4).val := by
    rw [pr_sp_desc_m, Formula.satisfies_conj_iff, pr_cut_term_sat_l I k hs tr,
      pr_base_sat_l I k hs tr _ _ (.conj (ra_si_name_delta_l ..) (rt_tuple0_delta_l ..))]
    simp only [Formula.satisfies_conj_iff, ra_si_name_sat_l k, rt_tuple0_sat_l Z.1, pr_eval_l]
    rfl
  have run a : (∃ b, Formula.satisfies (ξ a b) pr_sp_name_run_m) ↔
      Formula.satisfies (pr_sp_name_env_l ρ (f a)) pr_sp_replay_m := by
    rw [pr_sp_replay_m, rt_exists_sat_l]
    apply exists_congr
    intro b
    let w : Fin 9 → Term 9 := fun j => .bound (([0,1,2,4,5,6,7,3,8] : List (Fin 9)).get j)
    refine pr_sp_replay_body_congr_l k hs tr _ _ pr_sp_name_slots_l w ?_
    exact by rowₛ
  simp only [pr_sp_name_m, rt_exists_sat_l, Formula.satisfies_conj_iff]
  constructor
  · rintro ⟨a, b, hd, hv⟩
    obtain ⟨cut, name, tag⟩ := (desc a b).mp hd
    have h := name.congr_l Z (fun y hy => ((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy))
    have eq := ra_si_name_unique_l Z hw h code
    have same := rt_tuple_inj_l (eq ▸ tag) data
    have ev : f a = v := funext (fun j => Subtype.ext (congrFun same j))
    exact ev ▸ (run a).mp ⟨b, hv⟩
  · intro hv
    have zC := tr T tC z code.output_l.2
    obtain_dep ⟨D, cut⟩ := ra_cut_exists_l k B T
    have dC := (ja_value_closed_l K oa hC).2 T tC D (ra_cut_iff_l.mpr (fun y =>
      ((ra_cut_iff_l.mp cut) y).trans (and_congr_right fun hy => (same y (tr T tC y hy)).symm)))
    let a : Fin 8 → {y // M.mem y C} := fun j => [v 0,v 1,v 2,v 3,⟨z,zC⟩,⟨T,tC⟩,⟨W,wC⟩,⟨D,dC⟩].get j
    have va : f a = v := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))))
    obtain_dep ⟨b, hr⟩ := (run a).mpr (va.symm ▸ hv)
    exact ⟨a, b, (desc a b).mpr ⟨cut, code.congr_l Z (fun y hy =>
      (((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy)).symm), va.symm ▸ data⟩, hr⟩

theoremₛ ra_limit_omega_l (Z : M.Models ZF) {ω ρ} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ρ) : M.MemberSubset ω ρ := by
  let k := ZF.modelsKP Z
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) lim.1 with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact lim.1.transitive ω lt
  · obtain_dep ⟨n,_,ns⟩ := hw.exists_predecessor_of_mem_of_nonempty Z gt lim.2.1
    obtain_dep ⟨b,br,nb⟩ := lim.2.2 n ns.predecessor_mem
    exact (((ns b).mp br).elim (fun bn => KP.mem_irrefl_d k n ((lim.1.mem ns.predecessor_mem).transitive b bn n nb))
      (fun eq => KP.mem_irrefl_d k n (Z.1.eq_of_same_members b n eq ▸ nb))).elim

/-- 在给定极限高度处，用有限序数集给规范壳中的每个元素取名。 -/
theoremₛ Ra_sw_hull_d.ordinal_name_l (Z) {ω A B' α c C S ρ p β B T γ L H x}
    (hw oa hC)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B' S) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B'))
    (ob : M.IsOrdinal β) (hB : Ja_value_d A β B) (height : Ra_height_d ρ B)
    (bc : M.MemberSubset B C) (lim : M.IsLimitOrdinal ρ)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (seed : ∀ y, M.mem y T ↔ M.mem y ρ ∨ y = p)
    (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H) (xH : M.mem x H) :
    ∃ P, M.mem P B ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P ρ ∧
      ∀ η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hs.1.2.1) 3,
        (η.bound 1).val = P → (η.bound 2).val = p → (Formula.satisfies η pr_sp_name_m ↔ (η.bound 0).val = x) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tB := ja_value_trans_l K hB
  have cl := (ja_value_closed_l K ob hB).1
  have nt := ra_limit_omega_l Z hw lim
  have nat y (yw : M.mem y ω) := ((height y).mp (nt y yw)).1
  obtain_dep ⟨n, F, E, i, V, nw, fB, eB, fn, er, fv, ix, rows⟩ :=
    hull.program_l Z hw og hL cl (fun y hy => ((height y).mp hy).1) nat seed xH
  have iw := hw.transitive k n nw i (fv.input_mem_of_pairMember ix)
  let v : Fin 4 → {y // M.mem y B} := fun j => [⟨n,nat n nw⟩,⟨F,fB⟩,⟨E,eB⟩,⟨i,nat i iw⟩].get j
  obtain_dep ⟨z, data⟩ := rt_tuple_exists_l k (fun j => (v j).val)
  have zB := rd_tuple_mem_l k cl data (fun j => (v j).property)
  obtain_dep ⟨P, pB, fin, ord, U, uB, W, wB, code⟩ := ra_si_name_cover_l Z hw ob hB zB
  refine ⟨P, pB, fin, fun y hy => (height y).mpr ⟨tB P pB y hy, ord y hy⟩, fun η eq pe => ?_⟩
  let w (j : Fin 4) : {y // M.mem y C} := ⟨(v j).val, bc _ (v j).property⟩
  have nam := code.congr_l Z (fun y hy => same y (bc y (tB U uB y hy)))
  have hn := pr_sp_name_read_l Z hw oa hC hs same η w (bc U uB) (bc W wB) (eq.symm ▸ nam) data
  have rw' := pr_sp_replay_read_l Z hw oa hC og hL hs same (fun y hy => bc y (nat y hy))
    (pr_sp_name_env_l η w) nw fn er (fv.mono_target_l I hull.2.1.1) (fun l y q ly lq => pe.symm ▸ rows l y q ly lq)
  exact hn.trans (rw'.trans ⟨fun iy => fv.1.2 i _ _ iy ix, fun he => he.symm ▸ ix⟩)

/-- 每次规范取值都能改成不含最小化算子的单值 Σ₁ 定义。 -/
theoremₛ Ra_sw_hull_d.ordinal_def_l (Z) {ω A B' α c C S ρ p β B T γ L H x}
    (hw oa hC)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B' S) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B'))
    (ob hB height bc lim og hL seed hull xH) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ a n F r i e s, Ss1_formula_d I ω a n F r ∧ M.mem i ω ∧ M.mem e ω ∧ M.IsSetFunctionFromTo I s e ρ ∧
      ∀ y, M.mem y C → (Ssk_wit_d I ω c C p a i s y ↔ y = x) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  have pc := hull.2.1.1 p (hull.1 p ((seed p).mpr (.inr rfl)))
  have sub : M.MemberSubset ρ C := fun y hy => bc y ((height y).mp hy).1
  obtain_dep ⟨P, pB, fin, small, defn⟩ := hull.ordinal_name_l Z hw oa hC hs same ob hB height bc lim og hL seed xH
  have un : M.IsUnionOf ρ ρ := fun x => ⟨lim.2.2 x, fun ⟨b, br, xb⟩ => lim.1.transitive b br x xb⟩
  obtain_dep ⟨u, ur, bound⟩ := ZF.finite_union_bound_l I Z hw lim.1 un lim.2.1 fin small
  obtain_dep ⟨m, mw, le⟩ := fin
  obtain_dep ⟨n, s, nw, _, fn⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) mw le
  obtain_dep ⟨a, l, F, r, i, e, ha, iw, ew, en, read⟩ := pr_s1_finite_value_l I Z hw nw
    pr_sp_name_sigma1_l pr_sp_name_closed_l
  obtain_dep ⟨V,fv,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem nw) en (fn.1.1.mono_target_l I small) ur
  have w (y : {t // M.mem t C}) : Ssk_wit_d I ω c C p a i V y.val ↔ y.val = x :=
    (read fn.1.1 fn.2 bound (fv.mono_target_l I sub) app hs tr pc (bc P pB) y).trans (defn _ rfl rfl)
  exact ⟨a,l,F,r,i,e,V,ha,iw,ew,fv,fun y yc => w ⟨y,yc⟩⟩

/-- 实参列完全在投影以下的原生 Σ₁ Skolem 名字，其取值域恰为规范壳。 -/
theoremₛ Ra_r1_d.hull_native_l (Z) {ω A B' α c C S ρ p β B Q d R T H x γ L}
    (hw oa hC)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B' S) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B'))
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (og hL seed hull) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    M.mem x H ↔ ∃ a n F r i e s, Ss1_formula_d I ω a n F r ∧ M.mem i ω ∧ M.mem e ω ∧ M.IsSetFunctionFromTo I s e ρ ∧
      Ra_sw_val_d k A C L p a i s x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let tr := ja_value_trans_l K hC
  have ph := hull.1 p ((seed p).mpr (.inr rfl))
  constructor
  case mpr =>
    rintro ⟨a, n, F, r, i, e, s, ha, iw, ew, fn, val⟩
    have cert := val
    obtain_dep ⟨w, wC, _, _, _, _, _, _, pair⟩ := cert
    have xc := (pair.mem_l M tr wC).1
    have sub : M.MemberSubset ρ H := fun y hy => hull.1 y ((seed y).mpr (.inl hy))
    balance [hull.2.1.2, fn.mono_target_l]
  intro xH
  have pc := hull.2.1.1 p ph
  have xc := hull.2.1.1 x xH
  have sub : M.MemberSubset ρ C := fun y hy => h.initial y ((h.height y).mp hy).1
  have lim := ja_pr1_limit_l Z hw oa hC sub hρ
  obtain_dep ⟨a,l,F,r,i,e,V,ha,iw,ew,fv,uniq⟩ :=
    hull.ordinal_def_l Z hw oa hC hs same h.index.1 h.level h.height h.initial lim og hL seed xH
  have w (y : {t // M.mem t C}) := uniq y.val y.property
  have aC := ja_sformula_mem_l Z hw oa hC pc ha.1
  have vC := rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa hC).1 pc ew (fv.mono_target_l I sub)
  have iC := sub i (ja_pr1_omega_l Z hw oa hC hρ i iw)
  let η := envₛ[(smdl_structure_l I (R := S) hs.1.2.1) | p, a, i, V]
  have sk := ja_skw_l Z hw oa hC hs same η ha iw
  obtain_dep ⟨y, sat, _⟩ := sk.2 ⟨⟨x, xc⟩, (w ⟨x, xc⟩).mpr rfl⟩
  have eq := (w y).mp (sk.1 y sat)
  have val := (pr_skw_read_l Z oa hC og hL hs same (η.push y)).mp sat
  exact ⟨a, l, F, r, i, e, V, ha, iw, ew, fv, eq ▸ val⟩

/-- 整个规范壳上的三种原子关系由实际第一主码的对角记录读回。 -/
theoremₛ Ra_r1_d.hull_atom_l (Z) {ω A B' α c C S ρ p β B Q d R H X D j b x y}
    (hw oa hC)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B' S) (same : ∀ z, M.mem z C → (M.mem z A ↔ M.mem z B'))
    (hρ h)
    (hH : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H X D j b) (xH) (yH : M.mem y H)
    (o : Pr_name_atom) : ∃ q, M.mem q B ∧ (Rd_entry_d q q R ↔ o.read_d B' x y) := by
  obtain_dep ⟨_, γ, L, seed, og, hL, hull⟩ := hH.hull
  have pc := hull.2.1.1 p (hull.1 p ((seed p).mpr (.inr rfl)))
  have wo := (ra_order_coherence_l (ZF.models_kpi_l Z) og hL).2.1
  obtain_dep ⟨a, _, _, _, i, e, s, ha, iw, ew, fs, vx⟩ := (h.hull_native_l Z hw oa hC hs same hρ og hL seed hull).mp xH
  obtain_dep ⟨a', _, _, _, i', e', s', ha', iw', ew', fs', vy⟩ := (h.hull_native_l Z hw oa hC hs same hρ og hL seed hull).mp yH
  obtain_dep ⟨q, qB, diag⟩ := h.name_atom_l Z hw oa hC hs same hρ og hL pc ha iw ew fs ha' iw' ew' fs' o
  exact ⟨q, qB, diag.trans ⟨fun ⟨z, w, _, _, vz, vw, hm⟩ =>
    vz.unique_l vx wo ▸ vw.unique_l vy wo ▸ hm,
    fun hm => ⟨x, y, hull.2.1.1 x xH, hull.2.1.1 y yH, vx, vy, hm⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
