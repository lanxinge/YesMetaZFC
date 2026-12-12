import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemProgram

/-! # 有限 Skolem 程序的 Σ₁ 求值证书

每行在一个传递界内核验。把内部有限多行的界收成一列，再在共同传递界上只取
一次谓词迹。内部有限长度可为非标准自然数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private set_predicate Ra_sp_lt0_d / ra_sp_lt0_m (T R i j) in M :=
  ⟪∃ a ∈ T, ∃ b ∈ T, rd_entry0_sat_l(i, a, R) ∧ rd_entry0_sat_l(j, b, R) ∧ a ∈ b⟫

private theorem ra_sp_lt0_delta_l {d} (T R i j : Term d) : (ra_sp_lt0_m T R i j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))

private theorem ra_sp_lt0_read_l {T R i j : M.Domain} (tr : M.TransitiveSet T) (rT : M.mem R T) :
    Ra_sp_lt0_d T R i j ↔ Ra_sp_lower_d R i j := by
  refine ⟨fun ⟨a, _, b, _, h⟩ => ⟨a, b, h⟩, ?_⟩
  rintro ⟨a, b, ia, jb, ab⟩
  exact ⟨a, (rd_entry_transitive_l tr rT ia).2, b, (rd_entry_transitive_l tr rT jb).2, ia, jb, ab⟩

private set_predicate Ra_sp_arg0_d / ra_sp_arg0_m (T n V R j b s w e u) in M :=
  ⟪fn0_sat_l(b, n, w) ∧ fn0_sat_l(b, T, s) ∧ rd_entry0_sat_l(e, u, V) ∧ Ra_sp_lt0_d(T, R, e, j) ∧
    (∀ l ∈ b, ∀ z ∈ n, rd_entry0_sat_l(l, z, w) → ∃ x ∈ T,
      rd_entry0_sat_l(l, x, s) ∧ rd_entry0_sat_l(z, x, V) ∧ Ra_sp_lt0_d(T, R, z, j))⟫

private theorem ra_sp_arg0_delta_l {d} (T n V R j b s w e u : Term d) : (ra_sp_arg0_m T n V R j b s w e u).IsDelta0 :=
  .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (ra_sp_lt0_delta_l ..) <| .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
      .existsMem _ <| .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (ra_sp_lt0_delta_l ..))

variable (k : M.Models KP) in
private set_predicate Ra_sp_op0_d / ra_sp_op0_m (A T n V R j y d) in M using k, k.1 :=
  ⟪∃ a ∈ T, ∃ i ∈ T, ∃ w ∈ T, ∃ e ∈ T, ∃ b ∈ T, ∃ s ∈ T, ∃ u ∈ T,
    ∃ v₀ ∈ T, ∃ v₁ ∈ T, ∃ v₂ ∈ T, ∃ v₃ ∈ T, ∃ v₄ ∈ T, ∃ v₅ ∈ T, ∃ v₆ ∈ T, ∃ v₇ ∈ T,
    rt_tuple0_sat_l(rowₛ[a,i,w,e], d) ∧ Ra_sp_arg0_d(T, n, V, R, j, b, s, w, e, u) ∧
      Ra_sw_cert_d(A, v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, y, u, a, i, s)⟫

private theorem ra_sp_op0_delta_l {m} (A T n V R j y d : Term m) : (ra_sp_op0_m A T n V R j y d).IsDelta0 := by
  unfold ra_sp_op0_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (rt_tuple0_delta_l ..) (.conj (ra_sp_arg0_delta_l ..) (ra_sw_cert_delta_l ..))

variable (k : M.Models KP) in
private set_predicate Ra_sp_row0_d / ra_sp_row0_m (A T p P R n V j) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ R ∈ T ∧
    ∃ y ∈ T, ∃ q ∈ T, ∃ t ∈ T, ∃ d ∈ T,
      rd_entry0_sat_l(j, y, V) ∧ rd_entry0_sat_l(j, q, P) ∧ kpair0_sat_l(q, t, d) ∧
      ((num0_sat_l[0] (t) ∧ Formula.satisfies_extensionalEq_iff_eq(y, d)) ∨
        (num0_sat_l[1] (t) ∧ Formula.satisfies_extensionalEq_iff_eq(y, p)) ∨
        (num0_sat_l[2] (t) ∧ Ra_sp_op0_d(A, T, n, V, R, j, y, d)))⟫

private theorem ra_sp_row0_delta_l {d} (A T p P R n V j : Term d) : (ra_sp_row0_m A T p P R n V j).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem ..))) <| .conj (.mem ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (kpair0_delta_l ..) <|
    .disj (.conj (num0_delta_l ..) (.atom ..)) <|
    .disj (.conj (num0_delta_l ..) (.atom ..)) (.conj (num0_delta_l ..) (ra_sp_op0_delta_l ..))

variable (k : M.Models KP) in
private set_predicate Ra_sp_run0_d / ra_sp_run0_m (D U V n P R j x p) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ fn0_sat_l(n, U, V) ∧ rd_entry0_sat_l(j, x, V) ∧
    (∀ l ∈ n, ∃ T ∈ U, Ra_sp_row0_d(D, T, p, P, R, n, V, l))⟫

private theorem ra_sp_run0_delta_l {d} (D U V n P R j x p : Term d) : (ra_sp_run0_m D U V n P R j x p).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem ..))) (.conj (fn0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.forallMem _ (.existsMem _ (ra_sp_row0_delta_l ..)))))

private theorem ra_sp_op0_read_l {k : M.Models KP} {A T n V R j y d : M.Domain} :
    Ra_sp_op0_d k A T n V R j y d ↔ ∃ a i w e b s u,
      M.mem a T ∧ M.mem i T ∧ M.mem w T ∧ M.mem e T ∧ M.mem b T ∧ M.mem s T ∧ M.mem u T ∧
      Ra_sp_call_d d a i w e ∧ Ra_sp_arg0_d T n V R j b s w e u ∧
      ∃ v : Fin 8 → M.Domain, (∀ l, M.mem (v l) T) ∧
        Ra_sw_cert_d k A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) y u a i s := by
  constructor
  · rintro ⟨a, aT, i, iT, w, wT, e, eT, b, bT, s, sT, u, uT, v₀, h₀, v₁, h₁, v₂, h₂, v₃, h₃,
      v₄, h₄, v₅, h₅, v₆, h₆, v₇, h₇, ⟨c, hc, z, hz, e', he, eq⟩, arg, cert⟩
    change e' = e at eq
    let v : Fin 8 → M.Domain := fun j => [v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇].get j
    have hv : ∀ j, M.mem (v j) T := Fin.cases h₀ (Fin.cases h₁ (Fin.cases h₂ (Fin.cases h₃
      (Fin.cases h₄ (Fin.cases h₅ (Fin.cases h₆ (Fin.cases h₇ fun j => j.elim0)))))))
    exact ⟨a, i, w, e, b, s, u, aT, iT, wT, eT, bT, sT, uT, ⟨c, z, hc, hz, eq ▸ he⟩, arg, v, hv, cert⟩
  · rintro ⟨a, i, w, e, b, s, u, aT, iT, wT, eT, bT, sT, uT, ⟨c, z, hc, hz, he⟩, arg, v, hv, cert⟩
    exact ⟨a, aT, i, iT, w, wT, e, eT, b, bT, s, sT, u, uT, v 0, hv 0, v 1, hv 1, v 2, hv 2,
      v 3, hv 3, v 4, hv 4, v 5, hv 5, v 6, hv 6, v 7, hv 7, ⟨c, hc, z, hz, e, he, rfl⟩, arg, cert⟩

private theorem Ra_sp_row0_d.trace_l {k : M.Models KP} {A B T p P R n V j : M.Domain}
    (h : Ra_sp_row0_d k A T p P R n V j) (same : ∀ y, M.mem y T → (M.mem y A ↔ M.mem y B)) :
    Ra_sp_row0_d k B T p P R n V j := by
  obtain_dep ⟨tr, rT, y, yT, q, qT, t, tT, d, dT, jy, jq, tag, step⟩ := h
  refine ⟨tr, rT, y, yT, q, qT, t, tT, d, dT, jy, jq, tag, ?_⟩
  rcases step with h | h | ⟨ht, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · obtain_dep ⟨a, i, w, e, b, s, u, aT, iT, wT, eT, bT, sT, uT, call, arg, v, hv, cert⟩ := ra_sp_op0_read_l.mp h
    exact .inr (.inr ⟨ht, ra_sp_op0_read_l.mpr ⟨a, i, w, e, b, s, u, aT, iT, wT, eT, bT, sT, uT,
      call, arg, v, hv, (ra_sw_cert_trace_l (fun y hy => same y (tr _ (hv 1) y hy))
        (fun y hy => same y (tr _ (hv 6) y hy))).mp cert⟩⟩)

private theorem Ra_sp_row0_d.exec_l (Z : M.Models ZF) {A B α β c C S L T p P R n V j : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β) (hL : Ra_order_value_d A β C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B S) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (sub : M.MemberSubset T C) (h : Ra_sp_row0_d (ZF.modelsKP Z) B T p P R n V j) :
    ∃ y q, Rd_entry_d j y V ∧ Rd_entry_d j q P ∧ Ra_sp_exec_d (ZF.modelsKP Z) A C L p n V R j y q := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨tr, rT, y, yT, q, _, t, _, d, _, jy, jq, tag, step⟩ := h
  refine ⟨y, q, jy, jq, t, d, tag, ?_⟩
  rcases step with h | h | ⟨ht, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · obtain_dep ⟨a, i, w, e, b, s, u, aT, iT, _, _, _, sT, uT, call, arg, v, hv, cert⟩ := ra_sp_op0_read_l.mp h
    obtain_dep ⟨fw, fs, eu, low, par⟩ := arg
    have val := (ra_sw_cert_value_l Z oa hC ob hL hs same (sub y yT) (sub u uT) (sub a aT)
      (sub i iT) (sub s sT)).mp ⟨v, fun l => sub _ (hv l), cert⟩
    refine .inr (.inr ⟨ht, a, i, w, e, b, s, u, call, fn0_function_l k fw,
      fn0_function_l k (fs.mono_target_l sub), eu, (ra_sp_lt0_read_l tr rT).mp low, ?_, val⟩)
    intro l z lz
    obtain_dep ⟨x, _, lx, zx, lt⟩ := par l (fw.bound_l lz).1 z (fw.bound_l lz).2 lz
    exact ⟨x, lx, zx, (ra_sp_lt0_read_l tr rT).mp lt⟩

private theorem ja_sp_enclose_l (Z : M.Models ZF) {A α C x : M.Domain} (oa : M.IsOrdinal α)
    (hC : Ja_value_d A α C) (xC : M.mem x C) (J : List M.Domain) (hJ : ∀ v ∈ J, M.mem v C) :
    ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ (∀ v ∈ J, M.mem v T) := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨T, tC, tr, _⟩ := ja_transitive_enclosure_l Z hC xC
  obtain_dep ⟨U, uC, tu, _, h⟩ := rd_finite_enclosed_l k (ja_value_closed_l (ZF.models_kpi_l Z) oa hC).1 tC tr J
    (fun v hv => ja_transitive_enclosure_l Z hC (hJ v hv))
  exact ⟨U, uC, tu, h⟩

private theorem ra_sp_row0_exists_l (Z : M.Models ZF) {ω A B α β c C S L p P R n V j y q : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β) (hL : Ra_order_value_d A β C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B S) (same : ∀ z, M.mem z C → (M.mem z A ↔ M.mem z B))
    (nat : M.MemberSubset ω C) (rC : M.mem R C) (vC : M.mem V C) (pC : M.mem P C)
    (jy : Rd_entry_d j y V) (jq : Rd_entry_d j q P) {ρ}
    (h : Ra_sp_read_d (ZF.modelsKP Z) ω A C L ρ p n V R j y q) :
    ∃ T, M.mem T C ∧ Ra_sp_row0_d (ZF.modelsKP Z) B T p P R n V j := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let tr := ja_value_trans_l K hC
  obtain_dep ⟨t, d, tag, step⟩ := h
  have enclose (J : List M.Domain) (hJ : ∀ z ∈ J, M.mem z C) :
      ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem R T ∧ M.mem y T ∧ M.mem q T ∧ M.mem t T ∧ M.mem d T ∧
        M.mem V T ∧ (∀ z ∈ J, M.mem z T) := by
    obtain_dep ⟨T, tC, tr, mem⟩ := ja_sp_enclose_l Z oa hC vC (R :: V :: P :: J) (by simpa using ⟨rC, vC, pC, hJ⟩)
    have hV := mem V (by simp)
    have yT := (rd_entry_transitive_l tr hV jy).2
    have qT := (rd_entry_transitive_l tr (mem P (by simp)) jq).2
    have parts := tag.mem_l M tr qT
    exact ⟨T, tC, tr, mem R (by simp), yT, qT, parts.1, parts.2, hV, fun z hz => mem z (by simp [hz])⟩
  have seed (value : ((Num_d (M := M) 0 t ∧ y = d) ∨ (Num_d (M := M) 1 t ∧ y = p))) :
      ∃ T, M.mem T C ∧ Ra_sp_row0_d k B T p P R n V j := by
    obtain_dep ⟨T, tC, tr, rT, yT, qT, tT, dT, _, _⟩ := enclose [] (by simp)
    exact ⟨T, tC, tr, rT, y, yT, q, qT, t, tT, d, dT, jy, jq, tag, value.elim Or.inl (fun h => Or.inr (.inl h))⟩
  rcases step with h | h | h
  · exact seed (.inl ⟨h.1, h.2.2⟩)
  · exact seed (.inr h)
  · obtain_dep ⟨ht, a, _, _, _, i, w, e, b, s, u, call, _, _, bw, fw, fs, eu, low, par, value⟩ := h
    have slots {T} (tr : M.TransitiveSet T) (dT : M.mem d T) : M.mem a T ∧ M.mem i T ∧ M.mem w T ∧ M.mem e T := by
      obtain_dep ⟨c, z, hc, hz, he⟩ := call
      have h := hc.mem_l M tr dT
      have g := hz.mem_l M tr h.2
      have e := he.mem_l M tr g.2
      exact ⟨h.1, g.1, e.1, e.2⟩
    have mem := slots tr (tag.mem_l M tr (rd_entry_transitive_l tr pC jq).2).2
    have sC := rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa hC).1 vC bw fs
    obtain_dep ⟨v, hv, cert⟩ := (ra_sw_cert_value_l Z oa hC ob hL hs same (rd_entry_transitive_l tr vC jy).2
      (rd_entry_transitive_l tr vC eu).2 mem.1 mem.2.1 sC).mpr value
    obtain_dep ⟨T, tC, tr, rT, yT, qT, tT, dT, vT, hJ⟩ := enclose (b :: s :: List.ofFn v) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact nat _ bw
      rcases List.mem_cons.mp hx with rfl | hx
      · exact sC
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact hv j)
    obtain ⟨aT, iT, wT, eT⟩ := slots tr dT
    have sT := hJ s (by simp)
    have sr {l x} (h : Rd_entry_d l x s) := (rd_entry_transitive_l tr sT h).2
    have arg : Ra_sp_arg0_d T n V R j b s w e u := ⟨fn0_of_function_l k fw,
      (fn0_of_function_l k fs).retarget_l (fun _ _ h => sr h), eu, (ra_sp_lt0_read_l tr rT).mpr low, by
        intro l _ z _ lz
        obtain_dep ⟨x, lx, zx, lt⟩ := par l z lz
        exact ⟨x, sr lx, lx, zx, (ra_sp_lt0_read_l tr rT).mpr lt⟩⟩
    refine ⟨T, tC, tr, rT, y, yT, q, qT, t, tT, d, dT, jy, jq, tag, .inr (.inr ⟨ht, ra_sp_op0_read_l.mpr ?_⟩)⟩
    exact ⟨a, i, w, e, b, s, u, aT, iT, wT, eT, hJ b (by simp), sT,
      (rd_entry_transitive_l tr vT eu).2, call, arg, v, fun l =>
        hJ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨l, rfl⟩))), cert⟩

private noncomputable def pr_sp_trace_m {d} (U D : Term d) (φ : Formula 1 d) : Formula 1 d :=
  .conj (pr_cut_m U D) (pr_base_m φ)

private theorem pr_sp_trace_closed_l {d} (U D : Term d) (φ : Formula 1 d)
    (hU : U.freeSupport = []) (hD : D.freeSupport = []) (hφ : φ.FreeClosed) :
    (pr_sp_trace_m U D φ).FreeClosed := ⟨pr_cut_closed_l U D hU hD, pr_base_closed_l φ hφ⟩

noncomputable def pr_sp_replay_body_m {d} (D U V n P R j x p : Term d) : Formula 1 d :=
  pr_sp_trace_m U D (ra_sp_run0_m D U V n P R j x p)

theorem pr_sp_replay_body_delta_l {d} (D U V n P R j x p : Term d) :
    Pr_delta_d (pr_sp_replay_body_m D U V n P R j x p) := by
  unfold pr_sp_replay_body_m pr_sp_trace_m
  balance [Pr_delta_d.conj, Pr_delta_d.cut, Pr_delta_d.pure, ra_sp_run0_delta_l]

theorem pr_sp_replay_body_closed_l {d} (D U V n P R j x p : Term d)
    (hD : D.freeSupport = []) (hU : U.freeSupport = []) (hV : V.freeSupport = []) (hn : n.freeSupport = [])
    (hP : P.freeSupport = []) (hR : R.freeSupport = []) (hj : j.freeSupport = []) (hx : x.freeSupport = [])
    (hp : p.freeSupport = []) : (pr_sp_replay_body_m D U V n P R j x p).FreeClosed := by
  balance [pr_sp_trace_closed_l, ra_sp_run0_m_freeClosed]

/-- 自由槽为返回值、程序长度、指令表、阶段表、根索引和标准参数。 -/
noncomputable def pr_sp_replay_m : Formula 1 6 :=
  rt_exists_m 3 (pr_sp_replay_body_m (.bound 0) (.bound 1) (.bound 2) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 3) (.bound 8))

theorem pr_sp_replay_sigma1_l : Pr_sigma1_d pr_sp_replay_m := by
  unfold pr_sp_replay_m
  have h := pr_sp_replay_body_delta_l (d := 9) (.bound 0) (.bound 1) (.bound 2) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 3) (.bound 8)
  exact .existsE (.existsE (.existsE (.bounded h)))

theorem pr_sp_replay_closed_l : pr_sp_replay_m.FreeClosed := by
  unfold pr_sp_replay_m
  exact (rt_exists_closed_l _).mpr (pr_sp_replay_body_closed_l _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem pr_sp_replay_body_sat_l (k : M.Models KP) {c C B S : M.Domain}
    (hs : Spred_d (kp_pair_l k) c C B S) (tr : M.TransitiveSet C) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := S) hs.1.2.1) d) (D U V n P R j x p : Term d) :
    Formula.satisfies ρ (pr_sp_replay_body_m D U V n P R j x p) ↔
      Ra_cut_d B (U.eval ρ).val (D.eval ρ).val ∧ Ra_sp_run0_d k (D.eval ρ).val (U.eval ρ).val
        (V.eval ρ).val (n.eval ρ).val (P.eval ρ).val (R.eval ρ).val (j.eval ρ).val (x.eval ρ).val (p.eval ρ).val := by
  rw [pr_sp_replay_body_m, pr_sp_trace_m, Formula.satisfies_conj_iff, pr_cut_term_sat_l _ k hs tr,
    pr_base_sat_l _ k hs tr _ _ (ra_sp_run0_delta_l ..)]
  simpa only [pr_eval_l] using and_congr Iff.rfl (ra_sp_run0_sat_l k (pr_env_l _ (hs := hs) ρ) D U V n P R j x p)

theorem pr_sp_replay_body_congr_l (k : M.Models KP) {c C B S : M.Domain}
    (hs : Spred_d (kp_pair_l k) c C B S) (tr : M.TransitiveSet C) {m n}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := S) hs.1.2.1) m)
    (η : Env (smdl_structure_l (kp_pair_l k) (R := S) hs.1.2.1) n)
    (v : Fin 9 → Term m) (w : Fin 9 → Term n) (h : ∀ j, (v j).eval ρ = (w j).eval η) :
    Formula.satisfies ρ (pr_sp_replay_body_m (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) ↔
      Formula.satisfies η (pr_sp_replay_body_m (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8)) := by
  simp only [pr_sp_replay_body_sat_l k hs tr, h]

/-- 在原层用一条统一的 Σ₁ 式读有限程序。返回值是同一个实际值表的根值。 -/
theorem pr_sp_replay_read_l (Z : M.Models ZF) {ω A B α β c C S L ρ Y V : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β) (hL : Ra_order_value_d A β C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B S) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (nat : M.MemberSubset ω C)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hs.1.2.1) 6) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    let x := (η.bound 0).val
    let n := (η.bound 1).val
    let P := (η.bound 2).val
    let R := (η.bound 3).val
    let j := (η.bound 4).val
    let p := (η.bound 5).val
    M.mem n ω → M.IsSetFunctionFromTo I P n Y → M.IsSetFunctionFromTo I R n ω → M.IsSetFunctionFromTo I V n C →
    (∀ l y q, Rd_entry_d l y V → Rd_entry_d l q P → Ra_sp_read_d k ω A C L ρ p n V R l y q) →
    (Formula.satisfies η pr_sp_replay_m ↔ Rd_entry_d j x V) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let tr := ja_value_trans_l K hC
  let cl := (ja_value_closed_l K oa hC).1
  let x := (η.bound 0).val
  let n := (η.bound 1).val
  let P := (η.bound 2).val
  let R := (η.bound 3).val
  let j := (η.bound 4).val
  let p := (η.bound 5).val
  dsimp only
  intro nw fp fr fv rows
  have read : Formula.satisfies η pr_sp_replay_m ↔ ∃ W U D : {y // M.mem y C},
      Ra_cut_d B U.val D.val ∧ Ra_sp_run0_d k D.val U.val W.val n P R j x p := by
    simp only [pr_sp_replay_m, rt_exists_m, Formula.satisfies_exists_iff, pr_sp_replay_body_sat_l k hs tr]
    rfl
  rw [read]
  constructor
  · rintro ⟨W, U, D, cut, tu, fn, jx, test⟩
    have sub := tr U.val U.property
    have fw := fn0_function_l k (fn.mono_target_l sub)
    have valid l y q (ly : Rd_entry_d l y W.val) (lq : Rd_entry_d l q P) : Ra_sp_exec_d k A C L p n W.val R l y q := by
      obtain_dep ⟨T, tU, cert⟩ := test l (fw.input_mem_of_pairMember ly)
      have tsub := tu T tU
      have mark z (hz : M.mem z T) := (((ra_cut_iff_l.mp cut) z).trans (and_iff_right (tsub z hz)))
      obtain_dep ⟨y', q', ly', lq', ok⟩ := (cert.trace_l mark).exec_l Z oa hC ob hL hs same (fun z hz => sub z (tsub z hz))
      exact fw.1.2 l y' y ly' ly ▸ fp.1.2 l q' q lq' lq ▸ ok
    exact ra_sp_program_unique_l Z hw ob hL fp fr fw fv valid (fun l y q ly lq => (rows l y q ly lq).exec_l) ▸ jx
  · intro jx
    have vC := rd_finite_seq_mem_l Z hw cl (η.bound 0).property nw fv
    let ξ : Env M 6 := ⟨fun j => [V, n, R, P, p, B].get j, fun _ => x⟩
    let φ : BinarySchema 6 :=
      {code := closedₛ ra_sp_row0_m (.bound 7) .newest (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1)}
    have sat l T : φ.denote ξ l T ↔ Ra_sp_row0_d k B T p P R n V l := readₛ ra_sp_row0_sat_l k ..
    obtain_dep ⟨G, fg, hg⟩ := ZF.finite_uniformize_l I Z hw nw φ ξ (Y := C) (by
      intro l ln
      obtain_dep ⟨y, _, ly⟩ := fv.2.2 l ln
      obtain_dep ⟨q, _, lq⟩ := fp.2.2 l ln
      obtain_dep ⟨T, tC, cert⟩ := ra_sp_row0_exists_l Z hw oa hC ob hL hs same nat (η.bound 3).property vC
        (η.bound 2).property ly lq (rows l y q ly lq)
      exact ⟨T, tC, (sat l T).mpr cert⟩)
    have gC := rd_finite_seq_mem_l Z hw cl vC nw fg
    obtain_dep ⟨U, uC, tu, mem⟩ := ja_sp_enclose_l Z oa hC vC [G, V] (by simpa using And.intro gC vC)
    obtain_dep ⟨D, cut⟩ := ra_cut_exists_l k B U
    have dC := (ja_value_closed_l K oa hC).2 U uC D (ra_cut_iff_l.mpr fun z => ((ra_cut_iff_l.mp cut) z).trans
      (and_congr_right fun zU => (same z (tr U uC z zU)).symm))
    have fn := (fn0_of_function_l k fv).retarget_l fun _ _ ly => (rd_entry_transitive_l tu (mem V (by simp)) ly).2
    refine ⟨⟨V, vC⟩, ⟨U, uC⟩, ⟨D, dC⟩, cut, tu, fn, jx, ?_⟩
    intro l ln
    obtain_dep ⟨T, _, lt⟩ := fg.2.2 l ln
    have tU := (rd_entry_transitive_l tu (mem G (by simp)) lt).2
    exact ⟨T, tU, ((sat l T).mp (hg l T lt)).trace_l (fun z hz =>
      (((ra_cut_iff_l.mp cut) z).trans (and_iff_right (tu T tU z hz))).symm)⟩

end YesMetaZFC.SetTheory.InnerModel
