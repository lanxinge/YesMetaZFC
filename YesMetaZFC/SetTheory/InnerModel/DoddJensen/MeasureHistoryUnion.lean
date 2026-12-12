import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryUnique

/-! # 极限长度的单测度历史

替代公理收集各个较短历史的函数图，逐图取并。每份较短历史在自己的
定义域上精确恢复，因此极限阶段的见证仍使用原来的严格前缀。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) (a : Fin 4) in
private set_predicate Dj_history_column_d / dj_history_column_m[a] (D X V β F) in M using k, k.1 :=
  ⟪∃ v : 5, Dj_history0_d(D, X, V, β, v[0] , v[1] , v[2] , v[3] , v[4] ) ∧ esp_eq(v[⌜a.succ⌝ₛ] , F)⟫

/-- 已有所有严格较短历史时，极限长度的历史由这些实际函数图的并给出。 -/
theorem dj_history_union_l (Z : M.Models ZF) {D X V α : M.Domain} (lim : M.IsLimitOrdinal α)
    (h : ∀ β, M.mem β α → ∃ L Q G K U, Dj_history_d (ZF.modelsKP Z) D X V β L Q G K U) :
    ∃ L Q G K U, Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let H (β : M.Domain) (v : Fin 5 → M.Domain) :=
    Dj_history_d k D X V β (v 0) (v 1) (v 2) (v 3) (v 4)
  have old β (hb : M.mem β α) : ∃ v, H β v := by
    obtain_dep ⟨L, Q, G, K, U, p⟩ := h β hb
    exact ⟨fun a => [L, Q, G, K, U].get a, p⟩
  have collect (a : Fin 4) : ∃ F, ∀ x, M.mem x F ↔
      ∃ β v, M.mem β α ∧ H β v ∧ M.mem x (v a.succ) := by
    let ρ : Env M 3 := ⟨fun i => [D, X, V].get i, fun _ => α⟩
    let φ : BinarySchema 3 := {
      code := closedₛ dj_history_column_m a (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
    have sat β F : φ.denote ρ β F ↔ ∃ v, H β v ∧ v a.succ = F := by
      have r : φ.denote ρ β F ↔ Dj_history_column_d k a D X V β F := by
        simp only [φ, schema_eval, dj_history_column_sat_l k]; rfl
      exact r.trans (exists_congr fun _ => and_congr_left' (dj_history0_iff_l k))
    have total β (hb : M.mem β α) : ∃ f, φ.denote ρ β f :=
      (old β hb).elim fun v hv => ⟨v a.succ, (sat β _).mpr ⟨v, hv, rfl⟩⟩
    have unique β F F' (p : φ.denote ρ β F) (q : φ.denote ρ β F') : F = F' := by
      obtain_dep ⟨v, hv, rfl⟩ := (sat β F).mp p
      obtain_dep ⟨w, hw, rfl⟩ := (sat β F').mp q
      obtain ⟨_, eQ, eG, eK, eU⟩ := Dj_history_d.unique_l Z hv hw
      exact Fin.cases eQ (Fin.cases eG (Fin.cases eK (Fin.cases eU (fun i => Fin.elim0 i)))) a
    obtain_dep ⟨A, ha⟩ := ZF.exists_functionalImage Z φ ρ α total unique
    obtain_dep ⟨F, hf⟩ := KP.exists_union k A
    refine ⟨F, fun x => (hf x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨f, fa, xf⟩
      obtain_dep ⟨β, hb, spec⟩ := (ha f).mp fa
      obtain_dep ⟨v, hv, rfl⟩ := (sat β f).mp spec
      exact ⟨β, v, hb, hv, xf⟩
    · rintro ⟨β, v, hb, hv, hx⟩
      exact ⟨v a.succ, (ha _).mpr ⟨β, hb, (sat β _).mpr ⟨v, hv, rfl⟩⟩, hx⟩
  obtain_dep ⟨F, fs⟩ := Classical.axiomOfChoice collect
  have part a i x : Rd_entry_d i x (F a) ↔ ∃ β v, M.mem β α ∧ H β v ∧ Rd_entry_d i x (v a.succ) := by
    constructor
    · rintro ⟨p, ix, pf⟩
      obtain_dep ⟨β, v, hb, hv, pv⟩ := (fs a p).mp pf
      exact ⟨β, v, hb, hv, p, ix, pv⟩
    · rintro ⟨β, v, hb, hv, p, ix, pv⟩
      exact ⟨p, ix, (fs a p).mpr ⟨β, v, hb, hv, pv⟩⟩
  have funAt {β v} (p : H β v) (a : Fin 4) : M.IsSetFunction I (v a.succ) :=
    Fin.cases p.diagram.model_function (Fin.cases p.diagram.map_function
      (Fin.cases p.index_function (Fin.cases p.measure_function (fun i => Fin.elim0 i)))) a
  have grow {β γ v w} (p : H β v) (q : H γ w) (le : M.MemberSubset β γ) (a : Fin 4) :
      ∀ i x, Rd_entry_d i x (v a.succ) → Rd_entry_d i x (w a.succ) := by
    have r := Dj_history_d.compare_prefix_l Z q p le
    exact Fin.cases (fun i x ix => ((r.2.2.1.2 i x).mp ix).2)
      (Fin.cases (fun i x ix => ((r.2.2.2.1.2 i x).mp ix).2)
        (Fin.cases (fun i x ix => ((r.2.2.2.2.1.2 i x).mp ix).2)
          (Fin.cases (fun i x ix => ((r.2.2.2.2.2.2 i x).mp ix).2) (fun i => Fin.elim0 i)))) a
  have funcs a : M.IsSetFunction I (F a) := by
    refine ⟨fun p hp => ?_, fun i x y ix iy => ?_⟩
    · obtain_dep ⟨β, v, _, hv, hp⟩ := (fs a p).mp hp
      exact (funAt hv a).1 p hp
    · obtain_dep ⟨β, v, hb, hv, ix⟩ := (part a i x).mp ix
      obtain_dep ⟨γ, w, hg, hw, iy⟩ := (part a i y).mp iy
      rcases lim.1.compare_eq_l Z.1 hb hg with rfl | bg | gb
      · exact (funAt hw a).2 i x y (grow hv hw (fun _ t => t) a i x ix) iy
      · exact (funAt hw a).2 i x y (grow hv hw (hw.diagram.order.ordinal.transitive β bg) a i x ix) iy
      · exact (funAt hv a).2 i x y ix (grow hw hv (hv.diagram.order.ordinal.transitive γ gb) a i y iy)
  have fixed {β v} (hb : M.mem β α) (p : H β v) (a : Fin 4) (i x : M.Domain)
      (total : ∃ y, Rd_entry_d i y (v a.succ)) : Rd_entry_d i x (F a) ↔ Rd_entry_d i x (v a.succ) := by
    have up y (iy : Rd_entry_d i y (v a.succ)) := (part a i y).mpr ⟨β, v, hb, p, iy⟩
    refine ⟨fun ix => ?_, up x⟩
    obtain_dep ⟨y, iy⟩ := total
    exact (funcs a).2 i y x (up y iy) ix ▸ iy
  obtain_dep ⟨L, order, ls, _⟩ := it_linear_order_l k lim.1
  have linear i (hi : M.mem i α) j (hj : M.mem j α) : Rd_entry_d i j L ∨ Rd_entry_d j i L := by
    rcases lim.1.compare_eq_l Z.1 hi hj with rfl | ij | ji
    · exact .inl (order.refl i hi)
    · exact .inl ((ls i j).mpr ⟨hi, hj, .inr ij⟩)
    · exact .inr ((ls j i).mpr ⟨hj, hi, .inr ji⟩)
  have cofinal i (hi : M.mem i α) : ∃ β v, M.mem β α ∧ H β v ∧ M.mem i β := by
    obtain_dep ⟨β, hb, hiβ⟩ := lim.2.2 i hi
    obtain_dep ⟨v, hv⟩ := old β hb
    exact ⟨β, v, hb, hv, hiβ⟩
  have orderAt {β v} (hb : M.mem β α) (p : H β v) (i j : M.Domain) :
      Rd_entry_d i j (v 0) ↔ M.mem i β ∧ M.mem j β ∧ Rd_entry_d i j L :=
    (dj_linear_order_read_l k p.diagram.order (fun i j hi hj => p.linear i hi j hj)).trans
      (and_congr_right fun hi => and_congr_right fun hj =>
        ((ls i j).trans ((and_iff_right (lim.1.transitive β hb i hi)).trans
          (and_iff_right (lim.1.transitive β hb j hj)))).symm)
  have rowDom (a : Fin 4) (d : ∀ β v, H β v → M.IsDomainOf I β (v a.succ)) :
      M.IsDomainOf I α (F a) := by
    intro i
    constructor
    · intro hi
      obtain_dep ⟨β, v, hb, hv, hiβ⟩ := cofinal i hi
      obtain_dep ⟨x, ix⟩ := (d β v hv i).mp hiβ
      exact ⟨x, (part a i x).mpr ⟨β, v, hb, hv, ix⟩⟩
    · rintro ⟨x, ix⟩
      obtain_dep ⟨β, v, hb, hv, ix⟩ := (part a i x).mp ix
      exact lim.1.transitive β hb i ((d β v hv i).mpr ⟨x, ix⟩)
  have qd := rowDom 0 fun _ _ p => p.diagram.model_domain
  have kd := rowDom 2 fun _ _ p => p.index_domain
  have ud := rowDom 3 fun _ _ p => p.measure_domain
  have gd : M.IsDomainOf I L (F 1) := by
    intro t
    constructor
    · intro tL
      obtain_dep ⟨i, j, ij⟩ := order.relation t tL
      obtain_dep ⟨β, v, hb, hv, hj⟩ := cofinal j (order.bound i j ⟨t, ij, tL⟩).2
      have ie := order.forward i j ⟨t, ij, tL⟩
      have hi := ie.elim (fun e => e.symm ▸ hj) (hv.diagram.order.ordinal.transitive j hj i)
      obtain_dep ⟨s, pair, st⟩ := (orderAt hb hv i j).mpr ⟨hi, hj, t, ij, tL⟩
      obtain_dep ⟨f, tf⟩ := (hv.diagram.map_domain t).mp (kpair_unique_l M k.1 pair ij ▸ st)
      exact ⟨f, (part 1 t f).mpr ⟨β, v, hb, hv, tf⟩⟩
    · rintro ⟨f, tf⟩
      obtain_dep ⟨β, v, hb, hv, tf⟩ := (part 1 t f).mp tf
      have ht := (hv.diagram.map_domain t).mpr ⟨f, tf⟩
      obtain_dep ⟨i, j, ij⟩ := hv.diagram.order.relation t ht
      obtain_dep ⟨s, pair, sL⟩ := ((orderAt hb hv i j).mp ⟨t, ij, ht⟩).2.2
      exact kpair_unique_l M k.1 pair ij ▸ sL
  have pref {β v} (hb : M.mem β α) (p : H β v) :
      Dj_prefix_d β L (F 0) (F 1) (F 2) (F 3) (v 0) (v 1) (v 2) (v 3) (v 4) := by
    have restr (a : Fin 4) {B : M.Domain} (d : M.IsDomainOf I B (v a.succ)) : Dj_restr_d (F a) B (v a.succ) :=
      ⟨(funAt p a).1, fun i x => ⟨fun ix => ⟨(d i).mpr ⟨x, ix⟩, (part a i x).mpr ⟨β, v, hb, p, ix⟩⟩,
        fun ⟨hi, ix⟩ => (fixed hb p a i x ((d i).mp hi)).mp ix⟩⟩
    exact ⟨p.diagram.order.relation, orderAt hb p, restr 0 p.diagram.model_domain,
      restr 1 p.diagram.map_domain, restr 2 p.index_domain, restr 3 p.measure_domain⟩
  have bound {i j f} (ij : It_map_d (F 1) i j f) : Rd_entry_d i j L := by
    obtain_dep ⟨t, pair, tf⟩ := ij
    exact ⟨t, pair, (gd t).mpr ⟨f, tf⟩⟩
  have earlier {β v i j} (p : H β v) (hj : M.mem j β) (ij : Rd_entry_d i j L) : M.mem i β :=
    (order.forward i j ij).elim (fun e => e.symm ▸ hj) (p.diagram.order.ordinal.transitive j hj i)
  have maps {β v i j f} (hb : M.mem β α) (p : H β v) (hj : M.mem j β) :
      It_map_d (F 1) i j f ↔ It_map_d (v 2) i j f :=
    ⟨fun ij => ((pref hb p).map_l k gd).mpr ⟨earlier p hj (bound ij), hj, ij⟩,
      fun ij => (((pref hb p).map_l k gd).mp ij).2.2⟩
  have prev {β v i a Y W c R} (hb : M.mem β α) (p : H β v) (hi : M.mem i β)
      (s : Dj_at_d (F 0) (F 2) (F 3) i a Y W c R) : Dj_at_d (v 1) (v 3) (v 4) i a Y W c R :=
    ⟨(fixed hb p 2 i a ((p.index_domain i).mp hi)).mp s.1,
      (fixed hb p 3 i W ((p.measure_domain i).mp hi)).mp s.2.1,
      (fixed hb p 0 i c ((p.diagram.model_domain i).mp hi)).mp s.2.2.1, s.2.2.2⟩
  have stage_mem {i a Y W c R} (s : Dj_at_d (F 0) (F 2) (F 3) i a Y W c R) : M.mem i α :=
    (kd i).mpr ⟨a, s.1⟩
  have diag : It_rel_diagram_d I α L (F 0) (F 1) := by
    refine ⟨order, funcs 0, qd, ?_, funcs 1, gd, ?_, ?_, ?_⟩
    · intro i c ic
      obtain_dep ⟨β, v, _, hv, ic⟩ := (part 0 i c).mp ic
      exact hv.diagram.models i c ic
    · intro i j f c Y R d W S ij ic jd sy sw
      obtain_dep ⟨β, v, hb, hv, hj⟩ := cofinal j (order.bound i j (bound ij)).2
      have hi := earlier hv hj (bound ij)
      exact hv.diagram.relation i j f c Y R d W S ((maps hb hv hj).mp ij)
        ((fixed hb hv 0 i c ((hv.diagram.model_domain i).mp hi)).mp ic)
        ((fixed hb hv 0 j d ((hv.diagram.model_domain j).mp hj)).mp jd) sy sw
    · intro i f ii
      obtain_dep ⟨β, v, hb, hv, hi⟩ := cofinal i (order.bound i i (bound ii)).2
      exact hv.diagram.identity i f ((maps hb hv hi).mp ii)
    · intro i j l f g r ij jl il
      obtain_dep ⟨β, v, hb, hv, hl⟩ := cofinal l (order.bound j l (bound jl)).2
      exact hv.diagram.comp i j l f g r ((maps hb hv (earlier hv hl (bound jl))).mp ij)
        ((maps hb hv hl).mp jl) ((maps hb hv hl).mp il)
  refine ⟨L, F 0, F 1, F 2, F 3, diag, linear, funcs 2, kd, funcs 3, ud, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a Y W c R s
    obtain_dep ⟨β, v, hb, hv, hi⟩ := cofinal i (stage_mem s)
    balance [hv.stages, prev]
  · intro i j f a b ij ia jb
    obtain_dep ⟨β, v, hb, hv, hj⟩ := cofinal j (order.bound i j (bound ij)).2
    have hi := earlier hv hj (bound ij)
    exact hv.critical i j f a b ((maps hb hv hj).mp ij)
      ((fixed hb hv 2 i a ((hv.index_domain i).mp hi)).mp ia)
      ((fixed hb hv 2 j b ((hv.index_domain j).mp hj)).mp jb)
  · intro i a Y W c R zero s
    obtain_dep ⟨β, v, hb, hv, hi⟩ := cofinal i (stage_mem s)
    balance [hv.root, prev]
  · intro i j a Y W c R b Y' W' c' R' ij si sj
    obtain_dep ⟨β, v, hb, hv, hj⟩ := cofinal j (stage_mem sj)
    have hi := hv.diagram.order.ordinal.transitive j hj i ij.predecessor_mem
    obtain_dep ⟨f, hf, next⟩ := hv.successor i j a Y W c R b Y' W' c' R' ij (prev hb hv hi si) (prev hb hv hj sj)
    exact ⟨f, (maps hb hv hj).mpr hf, next⟩
  · intro j b Y W c R oj sj
    obtain_dep ⟨β, v, hb, hv, hj⟩ := cofinal j (stage_mem sj)
    obtain_dep ⟨l, q, g, a, u, P, pr, next, legs⟩ := hv.limit j b Y W c R oj (prev hb hv hj sj)
    obtain_dep ⟨l', q', g', a', u', p⟩ := dj_prefix_exists_l Z j L (F 0) (F 1) (F 2) (F 3)
    have p' := (pref hb hv).factor_l k p (hv.diagram.order.ordinal.transitive j hj)
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pr.unique_l k p'
    exact ⟨l, q, g, a, u, P, p, next, fun i f => (legs i f).trans (and_congr_right fun _ => (maps hb hv hj).symm)⟩

end YesMetaZFC.SetTheory.InnerModel
