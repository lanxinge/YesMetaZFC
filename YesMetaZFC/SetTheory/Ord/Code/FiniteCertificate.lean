import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate
import YesMetaZFC.SetTheory.Ord.Code.Sequence
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 内部有限自然数列的有界解码证书

在同一自然数方块中检查原序数编码的每一对坐标。折叠历史使用原递归，
所以方块大小和历史证书的选择不影响所解出的序列。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate Oc_sq_entry_d / oc_sq_entry_m (X P a b c) in M :=
  ⟪∃ p ∈ X, kpair0_sat_l(p, a, b) ∧ rd_entry0_sat_l(p, c, P)⟫

theorem oc_sq_entry_delta_l {d} (X P a b c : Term d) : (oc_sq_entry_m X P a b c).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

variable (k : M.Models KP) in
set_predicate Oc_nat_seq_d / oc_nat_seq_m (t X η P H s c) in M using k, k.1 :=
  ⟪KP.n0_sat_l(t) ∧ Oc_square_d(t, X, η, P) ∧ ∃ n ∈ t, ∃ m ∈ t,
    KP.succ0_sat_l(m, n) ∧ Fn0_d(n, t, s) ∧ Fn0_d(m, t, H) ∧
    (∃ e ∈ m, num0_sat_l[0] (e) ∧ rd_entry0_sat_l(e, e, H)) ∧
    (∀ i ∈ n, ∃ j ∈ m, KP.succ0_sat_l(j, i) ∧ ∃ a ∈ t, ∃ b ∈ t, ∃ d ∈ t,
       rd_entry0_sat_l(i, a, s) ∧ rd_entry0_sat_l(i, b, H) ∧ rd_entry0_sat_l(j, d, H) ∧ Oc_sq_entry_d(X, P, b, a, d)) ∧
    (∃ b ∈ t, rd_entry0_sat_l(n, b, H) ∧ Oc_sq_entry_d(X, P, n, b, c))⟫

theorem oc_nat_seq_delta_l {d} (t X η P H s c : Term d) : (oc_nat_seq_m t X η P H s c).IsDelta0 := by
  refine .conj (KP.n0_delta_l _) <| .conj (oc_square_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .conj (KP.succ0_delta_l ..) <|
    .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj
      (.existsMem _ (.conj (num0_delta_l ..) (rd_entry0_delta_l ..))) <| .conj ?_ ?_
  · exact .forallMem _ <| .existsMem _ <| .conj (KP.succ0_delta_l ..) <| .existsMem _ <| .existsMem _ <|
      .existsMem _ <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
      .conj (rd_entry0_delta_l ..) (oc_sq_entry_delta_l ..)
  · exact .existsMem _ (.conj (rd_entry0_delta_l ..) (oc_sq_entry_delta_l ..))

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 方块中已受界的坐标按原规范配对读回。 -/
theorem Oc_square_d.entry_l {t X η P a b c : M.Domain} (h : Oc_square_d t X η P)
    (ha : M.mem a t) (hb : M.mem b t) : Oc_sq_entry_d X P a b c ↔ Oc_pair_d I a b c := by
  refine ⟨fun e => ((h.codes_l Z a b c).mpr e).1, fun e => ?_⟩
  obtain_dep ⟨p, hp, tag⟩ := h.2.1.2 a ha b hb
  obtain_dep ⟨d, _, pd⟩ := h.2.2.2.1.2.1 p hp
  have eq := oc_pair_unique_l I Z ((h.codes_l Z a b d).mpr ⟨p, hp, tag, pd⟩).1 e
  exact ⟨p, hp, tag, eq ▸ pd⟩

/-- 自然数方块证书组成真正的原折叠历史，因而读回原编码。 -/
theorem Oc_nat_seq_d.sound_l {ω t X η P H s c : M.Domain} (hw : M.IsOmega ω)
    (h : Oc_nat_seq_d t X η P H s c) :
    Oc_seq_d I ω s c ∧ M.mem c ω := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have eq := hw'.eq_l Z.1 hw
  obtain_dep ⟨ht, sq, n, hnt, m, hmt, sm, fs, fH, ⟨e, _, he, eH⟩, step, b, hbt, bH, cb⟩ := h
  have tw : M.mem t ω := eq ▸ (nat t).mpr ht
  have ot := (hw.isOrdinal k).mem tw
  have hω := hw.isOrdinal k
  have mn := ot.mem hmt
  have sn := ot.mem hnt
  have fromS := fn0_function_l k fs
  have fromH := fn0_function_l k fH
  have recu : M.IsRecursiveSequence I (Oc_step_d I s) H m := by
    refine ⟨⟨mn, fromH.1, fromH.2.1⟩, fun i hi b hb => ?_⟩
    obtain_dep ⟨G, hG⟩ := ZF.exists_restriction Z I H i
    refine ⟨G, hG, ?_⟩
    rcases omega_cases_eq_l k hw he (hω.transitive t tw i (ot.transitive m hmt i hi)) with ie | ⟨j, hj, si⟩
    · subst i
      exact .inr ⟨fun ⟨v, a, u, q, _, _, _, qG, _⟩ => he q ((hG.2 q v).mp qG).1,
        (fromH.1.2 e b e hb eH).symm ▸ he⟩
    · have jn : M.mem j n := by
        rcases (sm i).mp hi with hin | eq
        · balance [sn.transitive, si.predecessor_mem]
        · exact (Z.1.eq_of_same_members i n eq) ▸ si.predecessor_mem
      obtain_dep ⟨q, _, sq', a, ha, b', hb', d, _, as, prev, next, code⟩ := step j jn
      have eq := sq'.eq Z.1 si
      subst q
      have eq := fromH.1.2 i d b next hb
      subst d
      have dom := hG.isDomainOf fromH.2.1 (mn.transitive i hi)
      exact .inl ⟨b', a, ⟨i, j, dom, si, hω.mem hj,
        (hG.2 j b').mpr ⟨si.predecessor_mem, prev⟩, as, ot.mem hb', ot.mem ha⟩,
        (sq.entry_l Z hb' ha).mp code⟩
  have ns : M.IsOrdinalValuedSequence I s n := ⟨⟨sn, fromS.1, fromS.2.1⟩,
    fun _ _ a ha => ot.mem (fromS.output_mem_of_pairMember ha)⟩
  have nw := hω.transitive t tw n hnt
  have code : Oc_seq_d I ω s c := ⟨n, b, nw, ns, recu.recursionValue_of_pairMember sm.predecessor_mem bH,
    (sq.entry_l Z hnt hbt).mp cb⟩
  exact ⟨code, oc_pair_natural_l I Z hw nw (hω.transitive t tw b hbt) (sq.entry_l Z hnt hbt |>.mp cb)⟩

/-- 一个内部有限自然数列的全部值有共同的自然数界。 -/
theorem oc_range_nat_bound_l {ω n s : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (hf : M.IsSetFunctionFromTo I s n ω) :
    ∃ t, M.mem t ω ∧ ∀ i a, M.PairMember I i a s → M.mem a t := by
  obtain_dep ⟨R, hr⟩ := ZF.exists_range_of_setFunction Z I hf.1 hf.2.1
  have f : M.IsSetFunctionFromTo I s n R := ⟨hf.1, hf.2.1, fun i hi => by
    obtain_dep ⟨a, _, ha⟩ := hf.2.2 i hi
    exact ⟨a, (hr a).mpr ⟨i, ha⟩, ha⟩⟩
  have fin : Finite_d I ω R := ZF.finite_image_l I Z hw
    ⟨n, hn, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ f
    (fun a ha => ((hr a).mp ha).imp (fun i h => ⟨f.input_mem_of_pairMember h, h⟩))
  obtain_dep ⟨t, tw, inc⟩ := ZF.finite_nat_bound_l I Z hw fin
    (fun a ha => ((hr a).mp ha).elim (fun _ => hf.output_mem_of_pairMember))
  exact ⟨t, tw, fun i a h => inc a ((hr a).mpr ⟨i, h⟩)⟩

/-- 原自然数列编码拥有实际局部证书，包含整张折叠历史及整个有限方块。 -/
theorem Oc_seq_d.finite_certificate_l {ω n s c : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I s n ω) (hn : M.mem n ω) (hc : Oc_seq_d I ω s c) :
    ∃ t X η P H, M.mem t ω ∧ Oc_nat_seq_d t X η P H s c := by
  let k := ZF.modelsKP Z
  let ow := hw.isOrdinal k
  obtain_dep ⟨n', b, _, seq, hb, bc⟩ := hc
  have nn := hf.2.1.eq Z.1 seq.1.2.2
  subst n'
  obtain_dep ⟨m, hm, mw⟩ := hw.1.2 n hn
  obtain_dep ⟨_, H, hist, _⟩ := oc_fold_exists_l I Z hf.1 (ow.mem mw)
  have bio i (hi : M.mem i m) : M.MemberSubset i n := by
    rcases (hm i).mp hi with hin | eq
    · exact (ow.mem hn).transitive i hin
    · exact Z.1.eq_of_same_members i n eq ▸ fun _ h => h
  have hfH : M.IsSetFunctionFromTo I H m ω := ⟨hist.1.2.1, hist.1.2.2, fun i hi => by
    obtain_dep ⟨b, bH⟩ := (hist.1.2.2 i).mp hi
    have bω := oc_fold_natural_l I Z hw i (ow.transitive m mw i hi) s b
      ((oc_seq_prefix_l I seq).mono_l I (bio i hi)) (fun _ _ _ h => hf.output_mem_of_pairMember h)
      (hist.recursionValue_of_pairMember hi bH)
    exact ⟨b, bω, bH⟩⟩
  obtain_dep ⟨v, vw, hv⟩ := oc_range_nat_bound_l Z hw hn hf
  obtain_dep ⟨w, ww, hwH⟩ := oc_range_nat_bound_l Z hw mw hfH
  obtain_dep ⟨a, hmax⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow vw ww
  have aw := hmax.mem vw ww
  obtain_dep ⟨d, hbig⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow aw mw
  obtain_dep ⟨t, ht, tw⟩ := hw.1.2 d (hbig.mem aw mw)
  have lift {u x y : M.Domain} (hu : M.mem u x) (hxy : M.mem x y ∨ x = y) (hy : M.mem y ω) :
      M.mem u y := hxy.elim (fun h => (ow.mem hy).transitive x h u hu) (fun h => h ▸ hu)
  have mt := (ht m).mpr (hbig.right_mem_or_eq.elim Or.inl (fun eq => .inr (eq ▸ fun _ => Iff.rfl)))
  have ot := ow.mem tw
  have nt := ot.transitive m mt n hm.predecessor_mem
  have vT i y (h : M.PairMember I i y s) : M.mem y t :=
    (ht y).mpr (.inl (lift (lift (hv i y h) hmax.left_mem_or_eq aw) hbig.left_mem_or_eq (hbig.mem aw mw)))
  have wT i y (h : M.PairMember I i y H) : M.mem y t :=
    (ht y).mpr (.inl (lift (lift (hwH i y h) hmax.right_mem_or_eq aw) hbig.left_mem_or_eq (hbig.mem aw mw)))
  have fromT {G u} (g : M.IsSetFunctionFromTo I G u ω)
      (b : ∀ i y, M.PairMember I i y G → M.mem y t) : Fn0_d u t G :=
    fn0_of_function_l k ⟨g.1, g.2.1, fun i hi => by
      obtain_dep ⟨y, _, hy⟩ := g.2.2 i hi
      exact ⟨y, b i y hy, hy⟩⟩
  obtain_dep ⟨X, prod⟩ := ZF.exists_cartesianProduct Z I t t
  obtain_dep ⟨η, P, sq⟩ := oc_square_exists_l Z ot prod
  obtain_dep ⟨z, hw', zn⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have tn := (zn t).mp ((hw'.eq_l Z.1 hw).symm ▸ tw)
  obtain_dep ⟨e, he, ew⟩ := hw.1.1
  have em : M.mem e m := by
    rcases ow.compare_eq_l Z.1 ew hn with eq | h | h
    · exact eq.symm ▸ hm.predecessor_mem
    · exact (hm e).mpr (.inl h)
    · exact (he n h).elim
  obtain_dep ⟨z, _, ez⟩ := hfH.2.2 e em
  have eq := Z.1.eq_of_empty_l (oc_fold_zero_l I he (hist.recursionValue_of_pairMember em ez)) he
  subst z
  obtain_dep ⟨l, _, nl⟩ := hfH.2.2 n hm.predecessor_mem
  have eq := oc_fold_unique_l I Z hf.1 (hist.recursionValue_of_pairMember hm.predecessor_mem nl) hb
  subst l
  refine ⟨t, X, η, P, H, tw, tn, sq, n, nt, m, mt, hm, fromT hf vT, fromT hfH wT,
    ⟨e, em, he, ez⟩, ?_, b, wT n b nl, nl, (sq.entry_l Z nt (wT n b nl)).mpr bc⟩
  intro i hi
  have iw := ow.transitive n hn i hi
  obtain_dep ⟨j, sj, jw⟩ := hw.1.2 i iw
  have jm : M.mem j m := by
    rcases ow.compare_eq_l Z.1 jw hn with eq | h | h
    · exact eq.symm ▸ hm.predecessor_mem
    · exact (hm j).mpr (.inl h)
    · rcases (sj n).mp h with h | h
      · exact (KP.mem_irrefl_d k n ((ow.mem hn).transitive i hi n h)).elim
      · exact (KP.mem_irrefl_d k n (Z.1.eq_of_same_members n i h ▸ hi)).elim
  obtain_dep ⟨a, aw, ia⟩ := hf.2.2 i hi
  obtain_dep ⟨u, _, iu⟩ := hfH.2.2 i ((hm i).mpr (.inl hi))
  obtain_dep ⟨v, _, jv⟩ := hfH.2.2 j jm
  obtain_dep ⟨u', hu', code⟩ := oc_fold_succ_l I Z hf.1 sj (ow.mem aw) ia
    (hist.recursionValue_of_pairMember jm jv)
  have eq := oc_fold_unique_l I Z hf.1 hu' (hist.recursionValue_of_pairMember ((hm i).mpr (.inl hi)) iu)
  subst u'
  exact ⟨j, jm, sj, a, vT i a ia, u, wT i u iu, v, wT j v jv, ia, iu, jv,
    (sq.entry_l Z (wT i u iu) (vT i a ia)).mpr code⟩

end YesMetaZFC.SetTheory
