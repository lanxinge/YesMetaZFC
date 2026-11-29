import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNSReading

/-! # 原 NS 商中短项的公式码及序数标签 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 如果旧集合可单射编号到 Ω 以下，常值像中的每个成员仍是一个旧常值。
    正规性只用于恒等类的完整读法。 -/
theorem cl_ns_bounded_const_l {Ω A β : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U)
    (s : Nu_rep_m I Ω) (βΩ : M.mem β Ω) (small : M.CardinalLessOrEqual I A β)
    (seed : let N := nu_pred_structure_l I hU Z
      N.IsOrdinal (nu_pred_class_l I hU s) ∧
      ∀ q, N.mem q (nu_pred_class_l I hU s) ↔ ∃ x, M.mem x Ω ∧ Nu_pred_image_d I hU x q) :
    let N := nu_pred_structure_l I hU Z
    ∀ p : N.Domain, Nu_pred_image_d I hU A p → ∀ q, N.mem q p ↔ ∃ x, M.mem x A ∧ Nu_pred_image_d I hU x q := by
  let N := nu_pred_structure_l I hU Z
  let nZ := ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)
  dsimp only
  intro p ip q
  refine ⟨?_,fun ⟨x,hx,ix⟩ => (nu_pred_image_member_l I hU ix ip).mpr hx⟩
  intro qp
  obtain ⟨e,ee⟩ := small
  obtain ⟨b,ib⟩ := nu_pred_image_total_l I hU Z β
  obtain ⟨E,iE⟩ := nu_pred_image_total_l I hU Z e
  have inj := nu_pred_injection_l hU CM ip ib iE ee
  obtain ⟨v,vb,qv⟩ := inj.1.2.2 q qp
  have bs := (seed.2 b).mpr ⟨β,βΩ,ib⟩
  obtain ⟨a,_,av⟩ := (seed.2 v).mp (seed.1.transitive b bs v vb)
  let φ : Formula 1 3 := Formula.existsMem (.bound 0) (rd_entry0_m .newest (.bound 2) (.bound 3))
  have fc : φ.FreeClosed := ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  let ρ : Env M 3 := ⟨Fin.cases A (Fin.cases a fun _ => e),fun _ => A⟩
  let τ : Env N 3 := ⟨Fin.cases p (Fin.cases v fun _ => E),fun _ => p⟩
  have left : Formula.satisfies ρ φ ↔ ∃ x, M.mem x A ∧ Rd_entry_d x a e := by
    simp only [φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have right : Formula.satisfies τ φ ↔ ∃ x, N.mem x p ∧ Rd_entry_d x v E := by
    simp only [φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l nZ.1]
    rfl
  obtain ⟨x,hx,xe⟩ := left.mp ((nu_pred_elementary_l hU CM φ fc ρ τ (Fin.cases ip (Fin.cases av fun _ => iE))).mp
    (right.mpr ⟨q,qp,qv⟩))
  obtain ⟨t,xt⟩ := nu_pred_image_total_l I hU Z x
  have eq := inj.2 t q v ((nu_pred_entry_l hU CM xt av iE).mpr xe) qv
  exact ⟨x,hx,eq ▸ xt⟩

/-- 常值嵌入逐个保持并反映标准自然数码。 -/
theorem cl_ns_num_l {Ω x : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U) {m : Nat}
    {q : (nu_pred_structure_l I hU Z).Domain} (xq : Nu_pred_image_d I hU x q) : Num_d m q ↔ Num_d m x := by
  let N := nu_pred_structure_l I hU Z
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let τ : Env N 1 := ⟨fun _ => q,fun _ => q⟩
  exact (num_sat_l m τ .newest).symm.trans
    ((nu_pred_elementary_l hU CM (num_m m .newest) (num_closed_l _ _ rfl) ρ τ (fun _ => xq)).trans (num_sat_l m ρ .newest))

/-- 原商中的 ω 和全部合法公式码均由原模型逐项恢复。 -/
theorem cl_ns_syntax_l {ω Ω : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U)
    (s : Nu_rep_m I Ω) (hw : M.IsOmega ω) (wΩ : M.mem ω Ω)
    (seed : let N := nu_pred_structure_l I hU Z
      N.IsOrdinal (nu_pred_class_l I hU s) ∧
      ∀ q, N.mem q (nu_pred_class_l I hU s) ↔ ∃ x, M.mem x Ω ∧ Nu_pred_image_d I hU x q) :
    let N := nu_pred_structure_l I hU Z
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)))
    ∀ w : N.Domain, Nu_pred_image_d I hU ω w → N.IsOmega w ∧
      (∀ n, N.mem n w ↔ ∃ i, M.mem i ω ∧ Nu_pred_image_d I hU i n) ∧
      ∀ a l F r, Sformula_d J w a l F r →
        ∃ b j G t, Sformula_d I ω b j G t ∧ Nu_pred_image_d I hU b a := by
  let N := nu_pred_structure_l I hU Z
  let nZ := ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)
  dsimp only
  intro w iw
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let τ : Env N 1 := ⟨fun _ => w,fun _ => w⟩
  have nw := (Formula.satisfies_isOmega_iff τ .newest).mp ((nu_pred_elementary_l hU CM
    (Formula.isOmega .newest) (Formula.isOmega_freeClosed _ rfl) ρ τ (fun _ => iw)).mpr
      ((Formula.satisfies_isOmega_iff ρ .newest).mpr hw))
  refine ⟨nw,?_,?_⟩
  · intro n
    refine ⟨?_,fun ⟨i,hi,in₀⟩ => (nu_pred_image_member_l I hU in₀ iw).mpr hi⟩
    intro hn
    have ws := (seed.2 w).mpr ⟨ω,wΩ,iw⟩
    obtain ⟨i,_,in₀⟩ := (seed.2 n).mp (seed.1.transitive w ws n hn)
    exact ⟨i,(nu_pred_image_member_l I hU in₀ iw).mp hn,in₀⟩
  · obtain ⟨C,k,hC,ck⟩ := scode_numbering_l I Z hw
    obtain ⟨D,iD⟩ := nu_pred_image_total_l I hU Z C
    let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => C),fun _ => ω⟩
    let τ : Env N 2 := ⟨Fin.cases w (fun _ => D),fun _ => w⟩
    have d := (scode_sat_l (kp_pair_l (ZF.modelsKP nZ)) nZ.1 τ (.bound 0) (.bound 1)).mp
      ((nu_pred_elementary_l hU CM (scode_m (.bound 0) (.bound 1)) (scode_m_freeClosed _ _ rfl rfl) ρ τ
        (Fin.cases iw fun _ => iD)).mpr ((scode_sat_l I Z.1 ρ (.bound 0) (.bound 1)).mpr hC))
    intro a l F r hf
    have aD := (d a).mpr ⟨l,F,r,hf⟩
    obtain ⟨b,bC,ba⟩ := (cl_ns_bounded_const_l CM hU s wΩ ⟨k,ck⟩ seed D iD a).mp aD
    obtain ⟨j,G,t,bf⟩ := (hC b).mp bC
    exact ⟨b,j,G,t,bf,ba⟩

/-- 短项的序数标签对应。低段取地面常值类，余下的每个指标由同一个自然数
    偏移得到。两个成员关系逐对相同。 -/
theorem cl_ns_em_labels_l {ω Ω ℓ : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U) (s : Nu_rep_m I Ω)
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω) (sum : M.IsOrdinalAddition I ℓ Ω ω) :
    let N := nu_pred_structure_l I hU Z
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)))
    let a := nu_pred_class_l I hU s
    ∀ w β : N.Domain, N.IsOmega w → N.IsOrdinal a → N.IsOrdinalAddition J β a w →
      (∀ q, N.mem q a ↔ ∃ x, M.mem x Ω ∧ Nu_pred_image_d I hU x q) →
      (∀ q, N.mem q w ↔ ∃ x, M.mem x ω ∧ Nu_pred_image_d I hU x q) →
      ∃ F : M.Domain → N.Domain → Prop,
        (∀ x, M.mem x ℓ ↔ ∃ y, F x y) ∧ (∀ y, N.mem y β ↔ ∃ x, F x y) ∧
        (∀ x y q r, F x q → F y r → (N.mem q r ↔ M.mem x y)) ∧ F Ω a := by
  let N := nu_pred_structure_l I hU Z
  let nZ := ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)
  let J := kp_pair_l (ZF.modelsKP nZ)
  let a := nu_pred_class_l I hU s
  change ∀ w β, N.IsOmega w → N.IsOrdinal a → N.IsOrdinalAddition J β a w → _
  intro w β nw oa ad head nat
  have ow := hw.isOrdinal K
  have nw₀ := nw.isOrdinal (ZF.modelsKP nZ)
  let F (x : M.Domain) (q : N.Domain) := (M.mem x Ω ∧ Nu_pred_image_d I hU x q) ∨
    ∃ n, M.mem n ω ∧ ∃ k, Nu_pred_image_d I hU n k ∧
      M.IsOrdinalAddition I x Ω n ∧ N.IsOrdinalAddition J q a k
  refine ⟨F,?_,?_,?_,?_⟩
  · intro x
    rw [ZF.ordinalAddition_mem_iff Z I ow sum]
    refine ⟨?_,?_⟩
    · rintro (hx | ⟨n,hn,hx⟩)
      · obtain ⟨q,xq⟩ := nu_pred_image_total_l I hU Z x
        exact ⟨q,Or.inl ⟨hx,xq⟩⟩
      · obtain ⟨k,nk⟩ := nu_pred_image_total_l I hU Z n
        have kw := (nat k).mpr ⟨n,hn,nk⟩
        obtain ⟨q,hq,_⟩ := ZF.ordinalAddition_existsUnique nZ J a (nw₀.mem kw)
        exact ⟨q,Or.inr ⟨n,hn,k,nk,hx,hq⟩⟩
    · rintro ⟨q,h | ⟨n,hn,k,nk,hx,hq⟩⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨n,hn,hx⟩
  · intro q
    rw [ZF.ordinalAddition_mem_iff nZ J nw₀ ad]
    refine ⟨?_,?_⟩
    · rintro (qa | ⟨k,kw,hq⟩)
      · obtain ⟨x,hx,xq⟩ := (head q).mp qa
        exact ⟨x,Or.inl ⟨hx,xq⟩⟩
      · obtain ⟨n,hn,nk⟩ := (nat k).mp kw
        obtain ⟨x,hx,_⟩ := ZF.ordinalAddition_existsUnique Z I Ω (ow.mem hn)
        exact ⟨x,Or.inr ⟨n,hn,k,nk,hx,hq⟩⟩
    · rintro ⟨x,h | ⟨n,hn,k,nk,hx,hq⟩⟩
      · exact Or.inl ((head q).mpr ⟨x,h.1,h.2⟩)
      · exact Or.inr ⟨k,(nat k).mpr ⟨n,hn,nk⟩,hq⟩
  · rintro x y q r (⟨hx,xq⟩ | ⟨n,hn,k,nk,hx,qk⟩) (⟨hy,yr⟩ | ⟨m,hm,l,ml,hy,rl⟩)
    · exact nu_pred_image_member_l I hU xq yr
    · exact ⟨fun _ => ZF.ordinalAddition_left_member_mem_value Z I oΩ (ow.mem hm) hx hy,fun _ =>
        ZF.ordinalAddition_left_member_mem_value nZ J oa (nw₀.mem ((nat l).mpr ⟨m,hm,ml⟩)) ((head q).mpr ⟨x,hx,xq⟩) rl⟩
    · exact ⟨fun h => (ZF.ordinalAddition_value_not_mem_left_member nZ J oa (nw₀.mem ((nat k).mpr ⟨n,hn,nk⟩))
        ((head r).mpr ⟨y,hy,yr⟩) qk h).elim,
        fun h => (ZF.ordinalAddition_value_not_mem_left_member Z I oΩ (ow.mem hn) hy hx h).elim⟩
    · exact (ZF.ordinalAddition_values_mem_iff nZ J oa (nw₀.mem ((nat k).mpr ⟨n,hn,nk⟩))
        (nw₀.mem ((nat l).mpr ⟨m,hm,ml⟩)) qk rl).trans ((nu_pred_image_member_l I hU nk ml).trans
          (ZF.ordinalAddition_values_mem_iff Z I oΩ (ow.mem hn) (ow.mem hm) hx hy).symm)
  · obtain ⟨k,hk,kw⟩ := nw.1.1
    obtain ⟨n,hn,nk⟩ := (nat k).mp kw
    have empty x (hx : M.mem x n) : False := by
      obtain ⟨q,xq⟩ := nu_pred_image_total_l I hU Z x
      exact hk q ((nu_pred_image_member_l I hU xq nk).mpr hx)
    exact Or.inr ⟨n,hn,k,nk,(ZF.ordinalAddition_zero_iff Z I empty).mpr rfl,
      (ZF.ordinalAddition_zero_iff nZ J hk).mpr rfl⟩

end YesMetaZFC.SetTheory.Pmax
