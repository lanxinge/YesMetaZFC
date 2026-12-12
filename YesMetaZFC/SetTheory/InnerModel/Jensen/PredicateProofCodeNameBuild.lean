import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeName

/-! # 有限序数参数覆盖相对 Jensen 层

在原层内形成降序叶表、有限规则列及三个方块证书，再取一个共同核验界。
额外的自然数选在全部自然数叶之上，因而仅由参数集即可识别。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 每个原层元素都由一个实际有限序数集唯一指定，所有核验见证都在原层内。 -/
theorem ra_si_name_cover_l (Z : M.Models ZF) {ω A α C x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hx : M.mem x C) :
    ∃ p, M.mem p C ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω p ∧ (∀ b, M.mem b p → M.IsOrdinal b) ∧
      ∃ T, M.mem T C ∧ ∃ W, M.mem W C ∧ Ra_si_name_d A T W p x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  obtain_dep ⟨w, hw', wnat⟩ := KPi.exists_omega_l K
  have nat b : M.mem b ω ↔ KP.N0_d b := (hw'.eq_l Z.1 hw) ▸ wnat b
  have nt b (bw : M.mem b ω) : M.mem b C := ja_natural_mem_l Z hC hx ((nat b).mp bw)
  obtain_dep ⟨B, m, L, par, mw, lC, l, desc, _⟩ := ra_pc_param_decreasing_l Z hw oa hC hx
  have ⟨finB, ordB⟩ := par.bounds_l Z hw tr
  obtain_dep ⟨bC, c, T, tC, F, fT, h, hT, cert, finF, root, leaves⟩ := par
  have ⟨_, cT, _, _, _⟩ := cert.at_l root
  obtain_dep ⟨k', k'w, less⟩ := finF
  obtain_dep ⟨n, R, nw, _, r⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) k'w less
  have rC := rd_finite_seq_mem_l Z hw cl hx nw (r.1.1.mono_target_l I (fun p hp => tr T tC p (cert.trans F fT p hp)))
  obtain_dep ⟨p, hp, hr⟩ := root
  obtain_dep ⟨i, hi, ip⟩ := r.2 p hp
  have row : Ra_si_row_d F R i h c x := ⟨p, hp, ip, hr⟩
  have iw := ow.transitive n nw i hi
  obtain_dep ⟨S, t, X, η, Q, tw, sf, trace⟩ := ra_si_trace_exists_l Z hw nw mw cert r l leaves
  have sC := rd_finite_seq_mem_l Z hw cl hx nw (sf.mono_target_l I nt)
  obtain ⟨xC, ηC, qC⟩ := rd_nat_square_mem_l Z hw tr cl nt tw trace.2.1
  have so : M.IsOrdinalValuedSequence I S n :=
    ⟨⟨ow.mem nw, sf.1, sf.2.1⟩, fun _ _ b hb => ow.mem (sf.output_mem_of_pairMember hb)⟩
  obtain_dep ⟨z, enc⟩ := oc_seq_exists_l I Z nw so
  have zw := oc_seq_natural_l I Z hw sf enc
  obtain_dep ⟨t₁, X₁, η₁, P₁, H, t₁C, x₁C, η₁C, p₁C, hC', seq⟩ :=
    ja_nat_seq_cert_l Z hw oa hC (nt z zw) sf nw enc
  obtain_dep ⟨D, hD⟩ := KP.intersection_exists_d k B ω
  have dB : M.MemberSubset D B := fun b hb => ((hD b).mp hb).1
  have dw : M.MemberSubset D ω := fun b hb => ((hD b).mp hb).2
  obtain_dep ⟨a, aw, bound⟩ := ZF.finite_nat_bound_l I Z hw (ZF.finite_subset_l I Z finB dB) dw
  obtain_dep ⟨b, hb, bw⟩ := hw.1.1
  obtain_dep ⟨e, ew, ecode⟩ := oc_quad_exists_l I Z hw zw iw aw bw
  obtain_dep ⟨t₂, st, t₂w⟩ := hw.1.2 e ew
  obtain_dep ⟨X₂, prod⟩ := ZF.exists_cartesianProduct Z I t₂ t₂
  obtain_dep ⟨η₂, P₂, sq⟩ := oc_square_exists_l Z (ow.mem t₂w) prod
  obtain ⟨zt, it, at', bt, unpack⟩ := ecode.square_l Z hw t₂w sq zw iw aw bw st.predecessor_mem
  obtain ⟨x₂C, η₂C, p₂C⟩ := rd_nat_square_mem_l Z hw tr cl nt t₂w sq
  have cap : M.MemberSubset a e := by
    rcases (st a).mp at' with lt | eq
    · exact (ow.mem ew).transitive a lt
    · exact (Z.1.eq_of_same_members a e eq) ▸ (fun _ h => h)
  have above b (bB : M.mem b B) (bw : M.mem b ω) : M.mem b e :=
    cap b (bound b ((hD b).mpr ⟨bB, bw⟩))
  have ne : ¬ M.mem e B := fun h => KP.mem_irrefl_d k e (above e h ew)
  obtain_dep ⟨p, pC, ins⟩ := rd_insert_closed_l k cl bC (nt e ew)
  have ep := (ins e).mpr (.inr rfl)
  have sub : M.MemberSubset B p := fun b hb => (ins b).mpr (.inl hb)
  have ord_p b (hp : M.mem b p) : M.IsOrdinal b :=
    ((ins b).mp hp).elim (fun hb => (ordB b hb).2) (fun eq => eq.symm ▸ ow.mem ew)
  have head : Ra_si_head_d p e B := ⟨ep, (nat e).mp ew, sub, fun b hp => by
    refine ⟨ord_p b hp, ?_, ⟨fun hb eq => ne (eq ▸ hb), fun he => ((ins b).mp hp).resolve_right he⟩⟩
    exact fun h => ((ins b).mp hp).elim (fun hb => .inl (above b hb ((nat b).mpr h))) Or.inr⟩
  have ls : Ra_si_list_d m B L := ⟨fn0_of_function_l k l.1.1, l.2,
    fun i _ j _ a _ b _ => desc i j a b⟩
  let Ls : List {u // M.mem u C} := [⟨B, bC⟩, ⟨z, nt z zw⟩, ⟨i, nt i iw⟩, ⟨n, nt n nw⟩, ⟨m, nt m mw⟩,
    ⟨S, sC⟩, ⟨L, lC⟩, ⟨R, rC⟩, ⟨t, nt t tw⟩, ⟨X, xC⟩, ⟨η, ηC⟩, ⟨Q, qC⟩,
    ⟨t₁, t₁C⟩, ⟨X₁, x₁C⟩, ⟨η₁, η₁C⟩, ⟨P₁, p₁C⟩, ⟨H, hC'⟩,
    ⟨t₂, nt t₂ t₂w⟩, ⟨X₂, x₂C⟩, ⟨η₂, η₂C⟩, ⟨P₂, p₂C⟩]
  obtain_dep ⟨W, wC, _, _, inside⟩ := rd_finite_enclosed_l k cl tC cert.trans (Ls.map Subtype.val) (by
    intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact ja_transitive_enclosure_l Z hC u.property)
  have seqW : Ra_si_seq_d W S z := ⟨t₁, inside t₁ (by simp [Ls]), X₁, inside X₁ (by simp [Ls]),
    η₁, inside η₁ (by simp [Ls]), P₁, inside P₁ (by simp [Ls]), H, inside H (by simp [Ls]), seq⟩
  have numW : Ra_si_number_d W e z i := ⟨t₂, inside t₂ (by simp [Ls]), X₂, inside X₂ (by simp [Ls]),
    η₂, inside η₂ (by simp [Ls]), P₂, inside P₂ (by simp [Ls]), (nat t₂).mp t₂w,
    sq, st.predecessor_mem, zt, it, a, at', b, bt, hb, unpack⟩
  exact ⟨p, pC, ZF.finite_insert_l I Z hw finB ins, ord_p, T, tC, W, wC,
    e, ep, B, inside B (by simp [Ls]), z, inside z (by simp [Ls]), i, inside i (by simp [Ls]),
    n, inside n (by simp [Ls]), m, inside m (by simp [Ls]), S, inside S (by simp [Ls]), L, inside L (by simp [Ls]),
    F, fT, R, inside R (by simp [Ls]), t, inside t (by simp [Ls]), X, inside X (by simp [Ls]),
    η, inside η (by simp [Ls]), Q, inside Q (by simp [Ls]), h, hT, c, cT,
    head, numW, seqW, (nat m).mp mw, hi, ls, trace, row⟩

end YesMetaZFC.SetTheory.InnerModel
