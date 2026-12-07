import YesMetaZFC.Model.Forcing.Proper.Generic.Countable
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.SetTheory.Card.FiniteSequenceLift
import YesMetaZFC.SetTheory.CountableChain
import YesMetaZFC.Model.Forcing.Names.SequenceForcing
import YesMetaZFC.Model.Forcing.Proper.Generic.Operations
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Embedding.Elementary

section _merged_0_Sequence
/-! # N[G] 参数列的内部有限名称提升

求值满射先在扩张中提升整个有限列，再由地有限列空间的满覆盖回拉函数图。
得到的是地模型的实际有限名称列，长度可以外部非标准；逐坐标求值等于原参数列。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R z U
local_alias "J" => kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
include O hZF hU

/-- N[G] 中任意内部有限参数列，都有取值于 N 的实际内部有限名称列。 -/
theorem ng_fseq_l {b N ω} {Y n f : (E).Domain} (hb : U b) (hω : M.IsOmega ω)
    (hY : ∀ x, x ∈ Y ↔ Ng_mem_d M B R z U N x)
    (e : M.Domain → (E).Domain) (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ s, M.mem s a ∧ e s = y)
    (hv : ∀ a t, Check_d M b a t → Qval_d M B R z U t (e a))
    (hn : n ∈ e ω) (hf : (E).IsSetFunctionFromTo J f n Y) :
    ∃ m t, M.mem m ω ∧ e m = n ∧ M.IsSetFunctionFromTo I t m N ∧
      ∀ i s, Entry_d M i s t → Name_d M B s ∧
        ∀ x, Entry_d E (e i) x f → Qval_d M B R z U s x := by
  have hE := preserves_zf_l O hZF hU
  have hw : (E).IsOmega (e ω) := image_omega_l (hEN := hE.1) e hi he hZF
    (internal_foundation_l O hZF hU) hω (fun T => KP.difference_exists_d (ZF.modelsKP hE) T (e ω))
  obtain_dep ⟨S, hS⟩ := ng_source_exists_l M hZF B N
  obtain_dep ⟨F, _, hF⟩ := ng_graph_l O hZF hU (hU.proper b hb).1
    (fun s hs => ((hS s).mp hs).2) e hv
  have hs : (E).IsSetSurjectiveOnto J F (e S) Y := by
    intro y hy
    obtain_dep ⟨s, hs, hv⟩ := (hY y).mp hy
    have hsS := (hS s).mpr ⟨hs, qval_name_l hv⟩
    exact ⟨e s, (he S (e s)).mpr ⟨s, hsS, rfl⟩, (hF (e s) y).mpr ⟨s, hsS, rfl, hv⟩⟩
  obtain_dep ⟨r, hr, hc⟩ := ZF.fseq_lift_l J hE hw hs hn hf
  obtain_dep ⟨T, hT⟩ := ZF.fseq_space_exists_l I hZF hω S
  have hT' := image_fseq_l hZF hE e hi he hω hw hT
  obtain_dep ⟨t, htT, htr⟩ := (he T r).mp ((hT' r).mpr ⟨n, hn, hr⟩)
  obtain_dep ⟨m, hm, ht⟩ := (hT t).mp htT
  have ht' := image_function_l (hEN := extension_ext_l O hZF hU) (hPN := internal_pair_l O hZF hU) e hi he ht
  have hmn : e m = n := ht'.2.1.eq hE.1 (htr.symm ▸ hr.2.1)
  refine_pack ⟨m, t, hm, hmn, ht.mono_target_l I (fun s hs => ((hS s).mp hs).1), fun i s his => ?_⟩
  refine ⟨((hS s).mp (ht.output_mem_of_pairMember his)).2, fun x hix => ?_⟩
  have hir := htr ▸ (image_entries_l e he ht.1.1 (e i) (e s)).mpr ⟨i, s, his, rfl, rfl⟩
  obtain_dep ⟨a, _, has, hax⟩ := (hF (e s) x).mp (hc (e i) (e s) x hir hix)
  exact hi has ▸ hax

/-- 回拉后整列装配为一个名称，其泛型值就是原内部有限参数图。 -/
theorem ng_fseq_name_l {b N ω} {Y n f : (E).Domain} (hb : U b) (hω : M.IsOmega ω)
    (hY : ∀ x, x ∈ Y ↔ Ng_mem_d M B R z U N x)
    (e : M.Domain → (E).Domain) (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ s, M.mem s a ∧ e s = y)
    (hv : ∀ a t, Check_d M b a t → Qval_d M B R z U t (e a))
    (hn : n ∈ e ω) (hf : (E).IsSetFunctionFromTo J f n Y) :
    ∃ m s t, M.mem m ω ∧ e m = n ∧ M.IsSetFunctionFromTo I s m N ∧
      Nseq_d M B b s t ∧ Qval_d M B R z U t f := by
  obtain_dep ⟨m, s, hm, hmn, hs, hc⟩ := ng_fseq_l O hZF hU hb hω hY e hi he hv hn hf
  obtain_dep ⟨t, ht⟩ := nseq_exists_l M hZF (hU.proper b hb).1 hs (fun i a ha => (hc i a ha).1)
  obtain_dep ⟨v, htv⟩ := name_value_l (R := R) (z := z) (U := U) ht.1
  obtain_dep ⟨hr, hgraph⟩ := nseq_value_l O hZF hU (hU.proper b hb).1 ht htv e hv
  have hEq : v = f := by
    apply entry_ext_l E (extension_ext_l O hZF hU) hr hf.1.1
    intro x y
    rw [hgraph x y]
    constructor
    · rintro ⟨i, a, hia, rfl, hay⟩
      have hin : e i ∈ n := hmn ▸ (image_member_l e hi he).mpr (hs.input_mem_of_pairMember hia)
      obtain_dep ⟨y', _, hiy⟩ := hf.2.2 (e i) hin
      exact qval_unique_l ((hc i a hia).2 y' hiy) hay ▸ hiy
    · intro hxy
      obtain ⟨i, him, rfl⟩ := (he m x).mp (hmn.symm ▸ hf.input_mem_of_pairMember hxy)
      obtain_dep ⟨a, _, hia⟩ := hs.2.2 i him
      exact ⟨i, a, hia, rfl, (hc i a hia).2 y hxy⟩
  exact_pack ⟨m, s, t, hm, hmn, hs, ht, hEq ▸ htv⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Sequence

section _merged_1_OperationLift
/-! # 主条件把统一有限元选择提升到 N[G]

判定运算的闭包使稠密集属于 N。主条件取得 p∈N∩G 后，把 p 追加到原参数列，
见证运算的闭包再给出 N 内名称。判定的否定分支由力迫真值及泛型有向性排除。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R z U
include O hU

/-- 已实际装配的两张运算图在同一个 N 上闭合，便统一提升全部标签及内部有限参数列。 -/
theorem ng_operation_lift_l {n} (φ : UnarySchema (n+3)) (ρ : Env M n)
    {b ω X u T S D K L N q m f l a i c d s}
    (hω : M.IsOmega ω) (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D T S)
    (hK : M.IsSetFunctionFromTo I K D X) (hL : M.IsSetFunctionFromTo I L D X)
    (hk : ∀ k A, Entry_d M k A K → Ng_dense_op_d φ ρ B R z b X k A)
    (hl : ∀ k t, Entry_d M k t L → Ng_select_op_d I φ ρ B R z b ω X u k t)
    (hNX : M.MemberSubset N X) (hKN : Fc_closed_d I ω T K N) (hLN : Fc_closed_d I ω T L N)
    (hm : Mstr_d M B R z N q) (hq : U q) (hmm : M.mem m ω) (hf : M.IsSetFunctionFromTo I f m N)
    (hlt : M.mem l T) (hla : KPair_d M l a i) (hc : Check_d M b a c) (hd : Check_d M b i d)
    (hs : Nseq_d M B b f s) (η : Env E (n+3))
    (hη : Env_val_d hZF (((ρ.push c).push d).push s) η)
    (hex : ∃ x, Ng_mem_d M B R z U X x ∧ φ.denote η x) :
    ∃ y, Ng_mem_d M B R z U N y ∧ φ.denote η y := by
  obtain_dep ⟨k, hlf⟩ := (I).total l f
  have hfS := (hS f).mpr ⟨m, hmm, hf.mono_target_l I hNX⟩
  obtain_dep ⟨A, _, hkA⟩ := hK.2.2 k ((hD k).mpr ⟨l, hlt, f, hfS, hlf⟩)
  have hAN := hKN A ⟨m, f, l, k, hmm, hf, hlt, hlf, hkA⟩
  obtain_dep ⟨l', f', hk', hA⟩ := hk k A hkA
  obtain_dep ⟨hll, hff⟩ := kpair_injective_l M hk' hlf
  subst l' f'
  obtain_dep ⟨p, hpN, hpA, hpU⟩ := mstr_generic_l hZF hU hq hm hAN (hA.dense_l O)
  have active : Ng_rule_has_d φ ρ B R z b X l f p := by
    rcases ((hA p).mp hpA).2.2 with h | h
    · exact h
    · obtain_dep ⟨x, ⟨t, htX, htx⟩, hφ⟩ := hex
      have hEnv := env_val_push_l hZF hη htx
      obtain_dep ⟨r, hr, htφ⟩ := (forcing_truth_l O hZF hU φ.code.erase φ.code.closed _ _ hEnv).mpr ((UnarySchema.denote_iff φ η x).mp hφ)
      obtain_dep ⟨v, hv, hvp, hvr⟩ := hU.directed p r hpU hr
      have hv' := hU.proper v hv
      have htφv := (forces_regular_l O hZF φ.code.erase _ (fun a => qval_name_l (hEnv a))).1
        r v (hU.proper r hr).1 ⟨hv'.1, hv'.2, hvr⟩ htφ
      exact (h v ⟨hv'.1, hv'.2, hvp⟩ ⟨t, htX,
        (ng_rule_decode_l hZF φ ρ hla hc hd hs).mpr ⟨qval_name_l htx, htφv⟩⟩).elim
  obtain_dep ⟨j, F, hj, hF, hEnd⟩ := ZF.fseq_end_exists_l I hZF hω hmm hf hpN
  obtain_dep ⟨k', hk'⟩ := (I).total l F
  have hFS := (hS F).mpr ⟨j, hj, hF.mono_target_l I hNX⟩
  obtain_dep ⟨t, _, hkt⟩ := hL.2.2 k' ((hD k').mpr ⟨l, hlt, F, hFS, hk'⟩)
  have htN := hLN t ⟨j, F, l, k', hj, hF, hlt, hk', hkt⟩
  obtain_dep ⟨l', F', hk'', ht⟩ := hl k' t hkt
  obtain_dep ⟨hll, hFF⟩ := kpair_injective_l M hk'' hk'
  subst l' F'
  have ht : Ng_rule_d φ ρ B R z b l f p t := by
    rcases ht with ⟨g, r, hEnd', ht⟩ | ⟨hn, _⟩
    · obtain_dep ⟨hgf, hrp⟩ := fseq_end_unique_l I hZF.1 hEnd' hEnd
      subst g r
      exact ht
    · obtain_dep ⟨v, hv, hv'⟩ := active
      exact (hn ⟨v, hv, f, p, hEnd, hv'⟩).elim
  obtain ⟨htName, htφ⟩ := (ng_rule_decode_l hZF φ ρ hla hc hd hs).mp ht
  obtain_dep ⟨y, hy⟩ := name_value_l (R := R) (z := z) (U := U) htName
  exact ⟨y, ⟨t, htN, hy⟩, (UnarySchema.denote_iff φ η y).mpr
    ((forcing_truth_l O hZF hU φ.code.erase φ.code.closed _ _
      (env_val_push_l hZF hη hy)).mp ⟨p, hpU, htφ⟩)⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_OperationLift

section _merged_2_Elementary
/-! # N[G] 对全部内部公式码的初等提升

有限名称列和公式码都先回拉到地模型，再用实际判定／选择图给出内部司寇伦闭包。
最后应用完整内部 Tarski–Vaught 定理。结论的载体是整个 N[G] 与整个 X[G]，
没有把 N[G] 截成与另一个集合的交，也没有标准性或外部良基性假设。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R z U
local_alias "J" => kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)

noncomputable def ng_elementary_env_l (w μ u : M.Domain) : Env M 3 :=
  ((⟨fun _ => w, fun _ => u⟩ : Env M 1).push μ).push u

/-- 由已构造的有限元运算图推出全内部初等性；本提升步骤只使用 ZF。 -/
theorem ng_elementary_l {b ω X u w μ C T S D K L N q}
    (hb : U b) (hω : M.IsOmega ω) (hu : Name_d M B u) (huN : M.mem u N)
    (hw : Check_d M b ω w) (hμ : Ng_name_d M B X μ)
    (hC : Scode_d I ω C) (hT : M.IsCartesianProduct I T C ω)
    (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D T S)
    (hK : M.IsSetFunctionFromTo I K D X) (hL : M.IsSetFunctionFromTo I L D X)
    (hk : ∀ k A, Entry_d M k A K → Ng_dense_op_d (ssk_mem_s kpair_convention_l)
      (ng_elementary_env_l w μ u) B R z b X k A)
    (hl : ∀ k t, Entry_d M k t L → Ng_select_op_d I (ssk_mem_s kpair_convention_l)
      (ng_elementary_env_l w μ u) B R z b ω X u k t)
    (hNX : M.MemberSubset N X) (hKN : Fc_closed_d I ω T K N) (hLN : Fc_closed_d I ω T L N)
    (hm : Mstr_d M B R z N q) (hq : U q) :
    ∃ Y Z v c A d H : (E).Domain,
      (∀ x, x ∈ Y ↔ Ng_mem_d M B R z U X x) ∧ (∀ x, x ∈ Z ↔ Ng_mem_d M B R z U N x) ∧
      (E).IsOmega v ∧ Smem_d J c Y A ∧ Ssub_d J c d Y A Z H ∧ Selem_d J v c d := by
  have hE := preserves_zf_l O hZF hU
  obtain_dep ⟨e, hv, he, hi⟩ := check_map_l O hZF hU hb
  have hωE : (E).IsOmega (e ω) := image_omega_l (hEN := hE.1) e hi he hZF
    (internal_foundation_l O hZF hU) hω (fun T => KP.difference_exists_d (ZF.modelsKP hE) T (e ω))
  have hCE := image_scode_l hZF hE e hi he hω hωE hC
  obtain ⟨Y, hμY⟩ := name_value_l (R := R) (z := z) (U := U) hμ.1
  have hY := ng_value_l O hZF hU hμ hμY
  obtain_dep ⟨Z, hZ⟩ := ng_set_l O hZF hU N
  obtain_dep ⟨v, huv⟩ := name_value_l (R := R) (z := z) (U := U) hu
  have hvZ := (hZ v).mpr ⟨u, huN, huv⟩
  have hZY : (E).MemberSubset Z Y := fun x hx => by
    obtain_dep ⟨t, ht, hx⟩ := (hZ x).mp hx
    exact (hY x).mpr ⟨t, hNX t ht, hx⟩
  obtain_dep ⟨c, A, hModel, hRel⟩ := smdl_membership_l J hE ⟨v, hZY v hvZ⟩
  have hMem : Smem_d J c Y A := ⟨hModel, hRel⟩
  let ρ := ng_elementary_env_l w μ u
  let η := ng_elementary_env_l (M := E) (e ω) Y v
  have hEnv : Env_val_d hZF ρ η := by
    intro t
    cases t with
    | free _ => exact huv
    | bound i => exact Fin.cases huv (Fin.cases hμY (fun _ => hv ω w hw)) i
  have hClosed : Ssk_closed_d J (e ω) c Y v (e C) Z := by
    intro a i n f ha hiω hn hf hex
    obtain ⟨a', ha', rfl⟩ := (he C a).mp ha
    obtain ⟨i', hi', rfl⟩ := (he ω i).mp hiω
    obtain_dep ⟨m, s, t, hmω, _, hs, ht, htf⟩ := ng_fseq_name_l O hZF hU hb hω hZ e hi he hv hn hf
    obtain_dep ⟨ca, hca, _, _⟩ := zf_check_l M hZF (hU.proper b hb).1 a'
    obtain_dep ⟨ci, hci, _, _⟩ := zf_check_l M hZF (hU.proper b hb).1 i'
    obtain_dep ⟨l, hlai⟩ := (I).total a' i'
    have hlT := (hT l).mpr ⟨a', ha', i', hi', hlai⟩
    let ξ := ((η.push (e a')).push (e i')).push f
    have hξ := env_val_push_l hZF (env_val_push_l hZF (env_val_push_l hZF hEnv (hv a' ca hca)) (hv i' ci hci)) htf
    have decode x : (ssk_mem_s kpair_convention_l).denote ξ x ↔
        x ∈ Y ∧ Ssk_wit_d J (e ω) c Y v (e a') (e i') f x :=
      (ssk_mem_sat_l J hE.1 (ξ.push x) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans
        (ssk_mem_decode_l J hE.1 hMem)
    have hex' : ∃ x, Ng_mem_d M B R z U X x ∧ (ssk_mem_s kpair_convention_l).denote ξ x := by
      obtain_dep ⟨x, hx, hφ⟩ := hex
      exact ⟨x, (hY x).mp hx, (decode x).mpr ⟨hx, hφ⟩⟩
    obtain_dep ⟨y, hy, hφ⟩ := ng_operation_lift_l O hZF hU (ssk_mem_s kpair_convention_l) ρ
      hω hS hD hK hL hk hl hNX hKN hLN hm hq hmω hs hlT hlai hca hci ht ξ hξ hex'
    exact ⟨y, (hZ y).mpr hy, ((decode y).mp hφ).2⟩
  obtain_dep ⟨d, H, hSub, hElem⟩ := selem_of_skolem_l J hE hωE hModel hCE hZY hvZ hClosed
  exact_pack ⟨Y, Z, e ω, c, A, d, H, hY, hZ, hωE, hMem, hSub, hElem⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Elementary
