import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemTable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.FinitaryProof

/-! # 规范 Skolem 壳的有限程序

种子节点保存低序数或标准参数标记。运算节点只保存原公式、变量编号和依赖
节点的索引列。值表和程序分开，依赖索引总指向严格较早的阶段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

set_predicate Ra_sp_call_d / ra_sp_call_m (q a i s d) in M :=
  ⟪∃ v w, kpair_sat_l(q, a, v) ∧ kpair_sat_l(v, i, w) ∧ kpair_sat_l(w, s, d)⟫

set_predicate Ra_sp_lower_d / ra_sp_lower_m (R i j) in M :=
  ⟪∃ u v, rd_entry0_sat_l(i, u, R) ∧ rd_entry0_sat_l(j, v, R) ∧ u ∈ v⟫

variable (k : M.Models KP) in
set_predicate Ra_sp_read_d / ra_sp_read_m (ω A C L ρ p n V R j y q) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ t d, kpair_sat_l(q, t, d) ∧
    ((num0_sat_l[0] (t) ∧ d ∈ ρ ∧ Formula.satisfies_extensionalEq_iff_eq(y, d)) ∨
      (num0_sat_l[1] (t) ∧ Formula.satisfies_extensionalEq_iff_eq(y, p)) ∨
      (num0_sat_l[2] (t) ∧ ∃ a m F r i w e b s u,
        Ra_sp_call_d(d, a, i, w, e) ∧ Ss1_formula_d(ω, a, m, F, r) ∧ i ∈ ω ∧ b ∈ ω ∧
        Formula.satisfies_isFunctionFromTo_iff(w, b, n) ∧ Formula.satisfies_isFunctionFromTo_iff(s, b, C) ∧
        rd_entry0_sat_l(e, u, V) ∧ Ra_sp_lower_d(R, e, j) ∧
        (∀ l z, rd_entry0_sat_l(l, z, w) →
          ∃ x, rd_entry0_sat_l(l, x, s) ∧ rd_entry0_sat_l(z, x, V) ∧ Ra_sp_lower_d(R, z, j)) ∧
        Ra_sw_val_d(A, C, L, u, a, i, s, y)))⟫

/-! 对已生成的程序，公式语法和序数种子由程序本身确定。执行只核验
逐行取参、取较早的依赖及规范选值，这样执行图不需要以投影为参数。 -/
variable (k : M.Models KP) in
set_predicate Ra_sp_exec_d / ra_sp_exec_m (A C L p n V R j y q) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ t d, kpair_sat_l(q, t, d) ∧
    ((num0_sat_l[0] (t) ∧ Formula.satisfies_extensionalEq_iff_eq(y, d)) ∨
      (num0_sat_l[1] (t) ∧ Formula.satisfies_extensionalEq_iff_eq(y, p)) ∨
      (num0_sat_l[2] (t) ∧ ∃ a i w e b s u,
        Ra_sp_call_d(d, a, i, w, e) ∧
        Formula.satisfies_isFunctionFromTo_iff(w, b, n) ∧ Formula.satisfies_isFunctionFromTo_iff(s, b, C) ∧
        rd_entry0_sat_l(e, u, V) ∧ Ra_sp_lower_d(R, e, j) ∧
        (∀ l z, rd_entry0_sat_l(l, z, w) →
          ∃ x, rd_entry0_sat_l(l, x, s) ∧ rd_entry0_sat_l(z, x, V) ∧ Ra_sp_lower_d(R, z, j)) ∧
        Ra_sw_val_d(A, C, L, u, a, i, s, y)))⟫

theorem Ra_sp_read_d.exec_l {k : M.Models KP} {ω A C L ρ p n V R j y q : M.Domain}
    (h : Ra_sp_read_d k ω A C L ρ p n V R j y q) : Ra_sp_exec_d k A C L p n V R j y q := by
  obtain_dep ⟨t, d, tag, h⟩ := h
  refine ⟨t, d, tag, ?_⟩
  rcases h with h | h | h
  · exact .inl ⟨h.1, h.2.2⟩
  · exact .inr (.inl h)
  · obtain_dep ⟨ht, a, _, _, _, i, w, e, b, s, u, call, _, _, _, rest⟩ := h
    exact .inr (.inr ⟨ht, a, i, w, e, b, s, u, call, rest⟩)

/-- 每个壳元素都有一个低层程序及其实际值表。运算只引用较小阶段的节点。 -/
theorem Ra_sw_hull_d.program_l (Z : M.Models ZF) {ω A α C L ρ p β B T H x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ord : Ra_order_value_d A α C L)
    (ob : M.IsOrdinal β) (hB : Ja_value_d A β B) (height : Ra_height_d ρ B) (nt : M.MemberSubset ω ρ)
    (h : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H)
    (seed : ∀ y, M.mem y T ↔ M.mem y ρ ∨ y = p) (xH : M.mem x H) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ n P R j V, M.mem n ω ∧ M.mem P B ∧ M.mem R B ∧
      M.IsSetFunctionFromTo I P n B ∧ M.IsSetFunctionFromTo I R n ω ∧ M.IsSetFunctionFromTo I V n H ∧
      Rd_entry_d j x V ∧ ∀ i y q, Rd_entry_d i y V → Rd_entry_d i q P →
        Ra_sp_read_d (ZF.modelsKP Z) ω A C L ρ p n V R i y q := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨D, G, _, Q, fn, read, _, qn, zero, step, union, _⟩ := h.chain_l Z hw oa ord
  obtain_dep ⟨E, f, fe, eH, xE, ff, rows⟩ := ZF.fc_chain_proof_l I Z hw qn zero step union x xH
  obtain_dep ⟨n, V, D', U, nw, bij, fu, keys⟩ := ZF.fc_rows_label_l I Z hw fe fn rows
  obtain_dep ⟨J, inv, back⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtain_dep ⟨R, fr, ranks⟩ := ZF.exists_compositionFunction Z I bij.1.1 ff
  have pR {i y l} (iy : Rd_entry_d i y V) (yl : Rd_entry_d y l f) : Rd_entry_d i l R :=
    (ranks i l).mpr ⟨bij.1.1.input_mem_of_pairMember iy, y, iy, yl⟩
  have low {u v i j} (iu : Rd_entry_d i u V) (jv : Rd_entry_d j v V) {a b}
      (ua : Rd_entry_d u a f) (vb : Rd_entry_d v b f) (ab : M.mem a b) : Ra_sp_lower_d R i j :=
    ⟨a, b, pR iu ua, pR jv vb, ab⟩
  have sub : M.MemberSubset ρ B := fun y hy => ((height y).mp hy).1
  have nat : M.MemberSubset ω B := fun y hy => sub y (nt y hy)
  have cl := (ja_value_closed_l K ob hB).1
  obtain_dep ⟨z, nz⟩ := num_exists_l k 0
  obtain_dep ⟨o, no⟩ := num_exists_l k 1
  obtain_dep ⟨t, nt'⟩ := num_exists_l k 2
  have zB := nat z (num_mem_l Z.1 hw nz)
  have oB := nat o (num_mem_l Z.1 hw no)
  have tB := nat t (num_mem_l Z.1 hw nt')
  have rB := rd_finite_seq_mem_l Z hw cl zB nw (fr.mono_target_l I nat)
  have pack {a b} (aB : M.mem a B) (bB : M.mem b B) :
      ∃ q, M.mem q B ∧ KPair_d M q a b := by
    obtain_dep ⟨q, tag⟩ := I.total a b
    exact ⟨q, cl .opair a b a aB bB aB q (rd_opair_value_l Z.1 tag), tag⟩
  have compile i y q (iy : Rd_entry_d i y V) (iq : Rd_entry_d i q U) :
      ∃ code, M.mem code B ∧ Ra_sp_read_d k ω A C L ρ p n V R i y code := by
    rcases keys i y q iy iq with yT | ⟨j, yj, row⟩
    · rcases (seed y).mp yT with yr | rfl
      · obtain_dep ⟨c, cB, tag⟩ := pack zB (sub y yr)
        exact ⟨c, cB, z, y, tag, .inl ⟨nz, yr, rfl⟩⟩
      · obtain_dep ⟨c, cB, tag⟩ := pack oB zB
        exact ⟨c, cB, o, z, tag, .inr (.inl ⟨no, rfl⟩)⟩
    · obtain_dep ⟨n₀, v, l, nw₀, fv, _, hq, qy, earlier⟩ := row
      obtain_dep ⟨l', v', a, i', s, b, u, e, hq', lbl, args, yC, value⟩ := (read q y).mp qy
      obtain ⟨rfl, rfl⟩ := I.injective hq hq'
      obtain_dep ⟨iw, _, m, F, r, _, _, ha⟩ := lbl
      obtain ⟨bw, _, _, _, fs, sv, last⟩ := args
      have into {l y} (ly : Rd_entry_d l y s) : Rd_entry_d l y v := by
        obtain ⟨p, tag, mem⟩ := ly
        exact ⟨p, tag, sv p mem⟩
      have fs' : M.IsSetFunctionFromTo I s b E := ⟨fs.1, fs.2.1,
        fun l lb => (fs.2.2 l lb).imp fun y h => ⟨fv.output_mem_of_pairMember (into h.2), h.2⟩⟩
      obtain_dep ⟨w, fw, wread⟩ := ZF.exists_compositionFunction Z I fs' inv.1.1
      obtain_dep ⟨d, dn, ud⟩ := inv.1.1.2.2 u (fv.output_mem_of_pairMember last)
      have dU := (back u d).mp ud
      have wB := rd_finite_seq_mem_l Z hw cl zB bw (fw.mono_target_l I (fun y hy =>
        nat y (hw.transitive k n nw y hy)))
      obtain_dep ⟨k₀, kB, kt⟩ := pack wB (nat d (hw.transitive k n nw d dn))
      obtain_dep ⟨k₁, kB', kt'⟩ := pack (nat i' iw) kB
      obtain_dep ⟨c₀, c₀B, c₀t⟩ := pack (rd_sformula_mem_l Z hw cl nat ha.1) kB'
      obtain_dep ⟨c, cB, ct⟩ := pack tB c₀B
      obtain_dep ⟨r₀, rj, ur₀⟩ := earlier b u last
      refine ⟨c, cB, t, c₀, ct, .inr (.inr ⟨nt', a, m, F, r, i', w, d, b, s, u, ⟨k₁, k₀, c₀t, kt', kt⟩,
        ha, iw, bw, fw, fs, dU, low dU iy ur₀ yj rj, ?_, value⟩)⟩
      intro l d ld
      obtain_dep ⟨_, z, lz, zd⟩ := (wread l d).mp ld
      obtain_dep ⟨r₁, rj, zr₁⟩ := earlier l z (into lz)
      have dz := (back z d).mp zd
      exact ⟨z, lz, dz, low dz iy zr₁ yj rj⟩
  let η : Env M 9 := ⟨fun j => [R, V, n, p, ρ, L, C, A, ω].get j, fun _ => C⟩
  let φ : BinarySchema 9 := {code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
    (ra_sp_read_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1)))}
  have sat i q : φ.denote η i q ↔ ∃ y, Rd_entry_d i y V ∧ Ra_sp_read_d k ω A C L ρ p n V R i y q := by
    simp only [φ, schema_read, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l k.1, ra_sp_read_sat_l k]; rfl
  obtain_dep ⟨P, fp, prog⟩ := ZF.finite_uniformize_l I Z hw nw φ η (Y := B) (by
    intro i iw
    obtain_dep ⟨y, _, iy⟩ := bij.1.1.2.2 i iw
    obtain_dep ⟨q, _, iq⟩ := fu.2.2 i iw
    obtain_dep ⟨c, cB, ok⟩ := compile i y q iy iq
    exact ⟨c, cB, (sat i c).mpr ⟨y, iy, ok⟩⟩)
  obtain_dep ⟨j, _, jx⟩ := bij.2 x xE
  exact ⟨n, P, R, j, V, nw, rd_finite_seq_mem_l Z hw cl zB nw fp, rB, fp, fr,
    bij.1.1.mono_target_l I eH, jx, fun i y q iy iq => by
      obtain_dep ⟨z, iz, ok⟩ := (sat i q).mp (prog i q iq)
      exact bij.1.1.1.2 i z y iz iy ▸ ok⟩

private theorem Ra_sp_call_d.inj_l {q a i w d a' i' w' d' : M.Domain}
    (h : Ra_sp_call_d q a i w d) (g : Ra_sp_call_d q a' i' w' d') :
    a = a' ∧ i = i' ∧ w = w' ∧ d = d' := by
  obtain_dep ⟨v, z, av, iz, hd⟩ := h
  obtain_dep ⟨v', z', av', iz', hd'⟩ := g
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M av av'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M iz iz'
  exact ⟨rfl, rfl, kpair_injective_l M hd hd'⟩

private theorem Ra_sp_exec_d.unique_l (Z : M.Models ZF) {A α C L p n V W R j x y q : M.Domain}
    (oa : M.IsOrdinal α) (ord : Ra_order_value_d A α C L)
    (h : Ra_sp_exec_d (ZF.modelsKP Z) A C L p n V R j x q)
    (g : Ra_sp_exec_d (ZF.modelsKP Z) A C L p n W R j y q)
    (earlier : ∀ i a b, Ra_sp_lower_d R i j → Rd_entry_d i a V → Rd_entry_d i b W → a = b) : x = y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨t, d, tag, hx⟩ := h
  obtain_dep ⟨t', d', tag', hy⟩ := g
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
  rcases hx with h | h | h <;> rcases hy with g | g | g
  · exact h.2.trans g.2.symm
  · exact (Nat.zero_ne_one (num_injective_l k h.1 g.1)).elim
  · exact (Nat.succ_ne_zero 1 (num_injective_l k g.1 h.1)).elim
  · exact (Nat.zero_ne_one (num_injective_l k g.1 h.1)).elim
  · exact h.2.trans g.2.symm
  · exact (Nat.succ_ne_succ_iff.mpr Nat.zero_ne_one (num_injective_l k h.1 g.1)).elim
  · exact (Nat.succ_ne_zero 1 (num_injective_l k h.1 g.1)).elim
  · exact (Nat.succ_ne_succ_iff.mpr Nat.zero_ne_one (num_injective_l k g.1 h.1)).elim
  · obtain_dep ⟨_, a, i, w, e, b, s, u, c, fw, fs, eu, low, params, val⟩ := h
    obtain_dep ⟨_, a', i', w', e', b', s', u', c', fw', fs', eu', _, params', val'⟩ := g
    obtain ⟨rfl, rfl, rfl, rfl⟩ := c.inj_l c'
    have eb := fw.2.1.eq Z.1 fw'.2.1
    subst b'
    have euu := earlier e u u' low eu eu'
    subst u'
    have common l (lb : M.mem l b) : ∃ x, Rd_entry_d l x s ∧ Rd_entry_d l x s' := by
      obtain_dep ⟨d, _, ld⟩ := fw.2.2 l lb
      obtain_dep ⟨a, la, da, low⟩ := params l d ld
      obtain_dep ⟨a', la', da', _⟩ := params' l d ld
      exact ⟨a, la, (earlier d a a' low da da').symm ▸ la'⟩
    have eq : s = s' := fs.1.1.eq_of_pairMember_iff Z.1 fs'.1.1 fun l w => ⟨fun lw => by
      obtain_dep ⟨x, hx, hx'⟩ := common l (fs.input_mem_of_pairMember lw)
      exact fs.1.2 l x w hx lw ▸ hx', fun lw => by
      obtain_dep ⟨x, hx, hx'⟩ := common l (fs'.input_mem_of_pairMember lw)
      exact fs'.1.2 l x w hx' lw ▸ hx⟩
    subst s'
    exact val.unique_l val' (ra_order_coherence_l (ZF.models_kpi_l Z) oa ord).2.1

private set_predicate Ra_sp_agree_d / ra_sp_agree_m (n R V W i) in M :=
  ⟪∀ j ∈ n, ∀ l ∈ i, rd_entry0_sat_l(j, l, R) → ∀ y z,
    rd_entry0_sat_l(j, y, V) → rd_entry0_sat_l(j, z, W) → Formula.satisfies_extensionalEq_iff_eq(y, z)⟫

/-- 同一个低层程序只有一张值表。归纳只使用节点所存的内部阶段。 -/
theorem ra_sp_program_unique_l (Z : M.Models ZF) {ω A α C L p n P B R V W : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ord : Ra_order_value_d A α C L)
    (fp : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) P n B)
    (fr : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) R n ω)
    (fv : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) V n C)
    (fw : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) W n C)
    (hv : ∀ i x q, Rd_entry_d i x V → Rd_entry_d i q P → Ra_sp_exec_d (ZF.modelsKP Z) A C L p n V R i x q)
    (hw' : ∀ i x q, Rd_entry_d i x W → Rd_entry_d i q P → Ra_sp_exec_d (ZF.modelsKP Z) A C L p n W R i x q) :
    V = W := by
  let k := ZF.modelsKP Z
  let ρ₀ : Env M 4 := ⟨fun j => [W, V, R, n].get j, fun _ => W⟩
  let φ : UnarySchema 4 := {code := closedₛ .neg (ra_sp_agree_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i : φ.denote ρ₀ i ↔ ¬ Ra_sp_agree_d n R V W i := by
    simp only [φ, schema_read, Formula.satisfies_neg_iff, ra_sp_agree_sat_l k.1]; rfl
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d Z φ ρ₀ ω
  have all : Ra_sp_agree_d n R V W ω := by
    apply (hw.isOrdinal k).induction (Ra_sp_agree_d n R V W)
      ⟨D, fun i => (hd i).trans (and_congr_right fun _ => sat i)⟩
    intro m _ ih j jn r rm jr x y jx jy
    obtain_dep ⟨q, _, jq⟩ := fp.2.2 j jn
    apply (hv j x q jx jq).unique_l Z oa ord (hw' j y q jy jq)
    intro l a b low la lb
    obtain_dep ⟨s, v, ls, jv, sv⟩ := low
    have eq := fr.1.2 j v r jv jr
    exact ih r rm l (fv.input_mem_of_pairMember la) s (eq ▸ sv) ls a b la lb
  have same {i x y} (ix : Rd_entry_d i x V) (iy : Rd_entry_d i y W) : x = y := by
    have iN := fv.input_mem_of_pairMember ix
    obtain_dep ⟨r, rw, ir⟩ := fr.2.2 i iN
    exact all i iN r rw ir x y ix iy
  exact fv.1.1.eq_of_pairMember_iff Z.1 fw.1.1 (fun i x => ⟨fun ix => by
    obtain_dep ⟨y, _, iy⟩ := fw.2.2 i (fv.input_mem_of_pairMember ix)
    exact (same ix iy).symm ▸ iy, fun iy => by
    obtain_dep ⟨y, _, ix⟩ := fv.2.2 i (fw.input_mem_of_pairMember iy)
    exact same ix iy ▸ ix⟩)

end YesMetaZFC.SetTheory.InnerModel
