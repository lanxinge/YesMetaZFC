import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNSCollapse
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpSuccessorFunction

section _merged_0_CriticalSharpNSReading
/-! # 在同一个原始商中读出两种后继函数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 同一个正规泛型中，后继函数代表读作常值俱乐部上恒等类的下一点。
    规范函数代表的全部成员则与原 γ 严格保序地对应。 -/
theorem cl_ns_raw_functions_l {ω Ω C γ π J Q R : M.Domain} {U : M.Domain → Prop}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (reg : M.IsRegularCardinal I Ω) (wΩ : M.mem ω Ω)
    (club : Oc_club_d Ω C) (oγ : M.IsOrdinal γ) (p : M.IsSetBijectionFromTo I π Ω γ)
    (ns : Ns_ideal_d Ω J) (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) :
    ∃ hU : Nu_filter_d Ω U,
      let N := nu_pred_structure_l I hU Z
      ∃ s f g : Nu_rep_m I Ω,
        N.Models ZFC ∧ (∀ i, M.mem i Ω → Rd_entry_d i i s.graph) ∧
        (∀ i a, Rd_entry_d i a f.graph ↔ M.mem i Ω ∧ Cl_ind_next_d C i a) ∧
        (∀ i a, Rd_entry_d i a g.graph ↔ M.mem i Ω ∧ Cl_otp_d i γ π a) ∧
        (∃ c : N.Domain, Nu_pred_image_d I hU C c ∧
          Cl_ind_next_d c (nu_pred_class_l I hU s) (nu_pred_class_l I hU f)) ∧
        N.IsOrdinal (nu_pred_class_l I hU s) ∧
        (∀ q, N.mem q (nu_pred_class_l I hU s) ↔ ∃ x, M.mem x Ω ∧ Nu_pred_image_d I hU x q) ∧
        (∀ A, M.MemberSubset A Ω → ∃ t : N.Domain,
          ∀ q, N.mem q t ↔ ∃ a, M.mem a A ∧ Nu_pred_image_d I hU a q) ∧
        N.IsOrdinal (nu_pred_class_l I hU f) ∧
        (N.IsOrdinal (nu_pred_class_l I hU g)) ∧
        ∃ H : M.Domain → N.Domain → Prop,
          (∀ x, M.mem x γ → ∃ q, N.mem q (nu_pred_class_l I hU g) ∧ H x q) ∧
          (∀ q, N.mem q (nu_pred_class_l I hU g) ↔ ∃ x, M.mem x γ ∧ H x q) ∧
          ∀ x y q r, H x q → H y r → (N.mem q r ↔ M.mem x y) := by
  obtain_dep ⟨hU,model,s,diag,below,subsets⟩ := cl_ns_raw_subsets_l CM hw wΩ reg ns pos order gen
  let N := nu_pred_structure_l I hU Z
  let nk := ZF.modelsKP (ZFC.models_zf_l model)
  obtain_dep ⟨f,ff,fs⟩ := cl_ind_next_graph_l Z hΩ.1 club
  obtain_dep ⟨g,gf,gs⟩ := cl_ns_canonical_graph_l CM hw hΩ oγ p.1.1.1
  let F := fn0_function_l K ff
  let G := fn0_function_l K gf
  let fr : Nu_rep_m I Ω := ⟨f,F.1,F.2.1⟩
  let gr : Nu_rep_m I Ω := ⟨g,G.1,G.2.1⟩
  have ordinalClass (r : Nu_rep_m I Ω) (hr : ∀ i, M.mem i Ω → ∃ x, M.IsOrdinal x ∧ Rd_entry_d i x r.graph) :
      N.IsOrdinal (nu_pred_class_l I hU r) := by
    let ρ : Env N 1 := ⟨fun _ => nu_pred_class_l I hU r,fun _ => nu_pred_class_l I hU r⟩
    apply (KP.ord0_sat_l nk ρ .newest).mp
    apply (nu_pred_project_l hU CM (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) (fun _ => r) ρ (fun _ => rfl) Ω).mpr
    refine ⟨Ω,hU.top,fun i hi => ?_⟩
    obtain_dep ⟨x,ox,ix⟩ := hr i hi
    exact ⟨fun _ => x,fun _ => ix,(KP.ord0_sat_l K (⟨fun _ => x,fun _ => Ω⟩ : Env M 1) .newest).mpr ox⟩
  refine_pack ⟨hU,s,fr,gr,model,diag,fs,gs,?_,ordinalClass s (fun i hi => ⟨i,hΩ.1.mem hi,diag i hi⟩),below,?_,?_,?_⟩
  · obtain_dep ⟨c,hc⟩ := nu_const_exists_l I Z (κ := Ω) C
    let r : Fin 3 → Nu_rep_m I Ω := Fin.cases c (Fin.cases s fun _ => fr)
    let ρ : Env N 3 := ⟨fun i => nu_pred_class_l I hU (r i),fun _ => nu_pred_class_l I hU c⟩
    let φ : Formula 1 3 := cl_ind_next_m (.bound 0) (.bound 1) (.bound 2)
    have fc : φ.FreeClosed := cl_ind_next_m_freeClosed _ _ _ rfl rfl rfl
    have sat := (nu_pred_project_l hU CM φ fc r ρ (fun _ => rfl) Ω).mpr (by
      refine ⟨Ω,hU.top,?_⟩
      intro i hi
      obtain_dep ⟨b,_,ib⟩ := ff.2.1 i hi
      let v : Fin 3 → M.Domain := Fin.cases C (Fin.cases i fun _ => b)
      exact ⟨v,Fin.cases (hc i hi) (Fin.cases (diag i hi) fun _ => ib),
        (cl_ind_next_sat_l (⟨v,fun _ => Ω⟩ : Env M 3) ..).mpr ((fs i b).mp ib).2⟩)
    exact ⟨nu_pred_class_l I hU c,⟨c,hc,rfl⟩,(cl_ind_next_sat_l ρ ..).mp sat⟩
  · intro A sub
    obtain_dep ⟨_,t,_,_,read⟩ := subsets A sub
    exact ⟨t,read⟩
  · apply ordinalClass fr
    intro i hi
    obtain_dep ⟨x,hx,ix⟩ := ff.2.1 i hi
    exact ⟨x,hΩ.1.mem hx,ix⟩
  · obtain_dep ⟨u,hu⟩ := nu_const_exists_l I Z (κ := Ω) γ
    obtain_dep ⟨v,hv⟩ := nu_const_exists_l I Z (κ := Ω) π
    let r : Fin 4 → Nu_rep_m I Ω := Fin.cases s (Fin.cases u (Fin.cases v fun _ => gr))
    let ρ : Env N 4 := ⟨fun i => nu_pred_class_l I hU (r i),fun _ => nu_pred_class_l I hU u⟩
    let φ : Formula 1 4 := cl_otp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    have fc : φ.FreeClosed := cl_otp_m_freeClosed _ _ _ _ rfl rfl rfl rfl
    have sat := (nu_pred_project_l hU CM φ fc r ρ (fun _ => rfl) Ω).mpr (by
      refine ⟨Ω,hU.top,?_⟩
      intro i hi
      obtain_dep ⟨b,_,ib⟩ := gf.2.1 i hi
      let a : Fin 4 → M.Domain := Fin.cases i (Fin.cases γ (Fin.cases π fun _ => b))
      exact ⟨a,Fin.cases (diag i hi) (Fin.cases (hu i hi) (Fin.cases (hv i hi) fun _ => ib)),
        (cl_otp_sat_l K (⟨a,fun _ => Ω⟩ : Env M 4) ..).mpr ((gs i b).mp ib).2⟩)
    obtain_dep ⟨A,R,F,slice⟩ := (cl_otp_sat_l nk ρ ..).mp sat
    let T : N.Domain := nu_pred_class_l I hU gr
    let qπ : N.Domain := nu_pred_class_l I hU v
    let qγ : N.Domain := nu_pred_class_l I hU u
    have iπ : Nu_pred_image_d I hU π qπ := ⟨v,hv,rfl⟩
    have iγ : Nu_pred_image_d I hU γ qγ := ⟨u,hu,rfl⟩
    let σ : Env M 1 := ⟨fun _ => γ,fun _ => γ⟩
    let τ : Env N 1 := ⟨fun _ => qγ,fun _ => qγ⟩
    have oqγ := (KP.ord0_sat_l nk τ .newest).mp ((nu_pred_elementary_l hU CM (KP.ord0_m .newest)
      (KP.ord0_m_freeClosed _ rfl) σ τ (fun _ => iγ)).mpr ((KP.ord0_sat_l K σ .newest).mpr oγ))
    obtain ⟨qΩ,iΩ⟩ := nu_pred_image_total_l I hU Z Ω
    have inj := nu_pred_injection_l hU CM iΩ iγ iπ p.1
    have source (q : N.Domain) : N.mem q A ↔ ∃ x, M.mem x γ ∧ Nu_pred_image_d I hU x q := by
      constructor
      · intro qa
        obtain_dep ⟨_,i,id,iq⟩ := slice.carrier_l.mp qa
        obtain_dep ⟨a,aΩ,ia⟩ := (below i).mp id
        obtain_dep ⟨x,xγ,ax⟩ := p.1.1.2.2 a aΩ
        obtain_dep ⟨z,xz⟩ := nu_pred_image_total_l I hU Z x
        have iz := (nu_pred_entry_l hU CM ia xz iπ).mpr ax
        exact ⟨x,xγ,(inj.1.1.2 i q z iq iz).symm ▸ xz⟩
      · rintro ⟨x,xγ,xq⟩
        obtain_dep ⟨a,aΩ,ax⟩ := p.2 x xγ
        obtain_dep ⟨i,ai⟩ := nu_pred_image_total_l I hU Z a
        exact slice.carrier_l.mpr ⟨(nu_pred_image_member_l I hU xq iγ).mpr xγ,i,
          (below i).mpr ⟨a,aΩ,ai⟩,(nu_pred_entry_l hU CM ai xq iπ).mpr ax⟩
    let H (x : M.Domain) (y : N.Domain) := ∃ a, N.mem a A ∧ Nu_pred_image_d I hU x a ∧ Rd_entry_d a y F
    let iso := slice.2.2.2
    refine ⟨cl_slice_ordinal_l nk oqγ slice,H,?_,?_,?_⟩
    · intro x xγ
      obtain_dep ⟨a,xa⟩ := nu_pred_image_total_l I hU Z x
      have aA := (source a).mpr ⟨x,xγ,xa⟩
      obtain_dep ⟨y,yT,ay⟩ := iso.function.2.1 a aA
      exact_pack ⟨y,yT,a,aA,xa,ay⟩
    · intro y
      constructor
      · intro yT
        obtain_dep ⟨a,aA,ay⟩ := iso.onto y yT
        obtain_dep ⟨x,xγ,xa⟩ := (source a).mp aA
        exact_pack ⟨x,xγ,a,aA,xa,ay⟩
      · rintro ⟨x,_,a,_,_,ay⟩
        exact (iso.function.bound_l ay).2
    · rintro x y q r ⟨a,aA,xa,aq⟩ ⟨b,bA,yb,br⟩
      exact (iso.member a aA b bA q (iso.function.bound_l aq).2 r (iso.function.bound_l br).2 aq br).symm.trans
        ((cl_mem_graph_l nk slice.2.2.1).trans
          ((and_iff_right aA).trans ((and_iff_right bA).trans (nu_pred_image_member_l I hU xa yb))))

end YesMetaZFC.SetTheory.Pmax
end _merged_0_CriticalSharpNSReading

section _merged_1_CriticalSharpNSLabels
/-! # 原 NS 商中短项的公式码及序数标签 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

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
  obtain_dep ⟨e,ee⟩ := small
  obtain_dep ⟨b,ib⟩ := nu_pred_image_total_l I hU Z β
  obtain_dep ⟨E,iE⟩ := nu_pred_image_total_l I hU Z e
  have inj := nu_pred_injection_l hU CM ip ib iE ee
  obtain_dep ⟨v,vb,qv⟩ := inj.1.2.2 q qp
  have bs := (seed.2 b).mpr ⟨β,βΩ,ib⟩
  obtain_dep ⟨a,_,av⟩ := (seed.2 v).mp (seed.1.transitive b bs v vb)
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
  obtain_dep ⟨x,hx,xe⟩ := left.mp ((nu_pred_elementary_l hU CM φ fc ρ τ (Fin.cases ip (Fin.cases av fun _ => iE))).mp
    (right.mpr ⟨q,qp,qv⟩))
  obtain_dep ⟨t,xt⟩ := nu_pred_image_total_l I hU Z x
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
    obtain_dep ⟨i,_,in₀⟩ := (seed.2 n).mp (seed.1.transitive w ws n hn)
    exact ⟨i,(nu_pred_image_member_l I hU in₀ iw).mp hn,in₀⟩
  · obtain_dep ⟨C,k,hC,ck⟩ := scode_numbering_l I Z hw
    obtain_dep ⟨D,iD⟩ := nu_pred_image_total_l I hU Z C
    let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => C),fun _ => ω⟩
    let τ : Env N 2 := ⟨Fin.cases w (fun _ => D),fun _ => w⟩
    have d := (scode_sat_l (kp_pair_l (ZF.modelsKP nZ)) nZ.1 τ (.bound 0) (.bound 1)).mp
      ((nu_pred_elementary_l hU CM (scode_m (.bound 0) (.bound 1)) (scode_m_freeClosed _ _ rfl rfl) ρ τ
        (Fin.cases iw fun _ => iD)).mpr ((scode_sat_l I Z.1 ρ (.bound 0) (.bound 1)).mpr hC))
    intro a l F r hf
    have aD := (d a).mpr ⟨l,F,r,hf⟩
    obtain_dep ⟨b,bC,ba⟩ := (cl_ns_bounded_const_l CM hU s wΩ ⟨k,ck⟩ seed D iD a).mp aD
    obtain_dep ⟨j,G,t,bf⟩ := (hC b).mp bC
    exact_pack ⟨b,j,G,t,bf,ba⟩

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
      · obtain_dep ⟨q,xq⟩ := nu_pred_image_total_l I hU Z x
        exact ⟨q,Or.inl ⟨hx,xq⟩⟩
      · obtain_dep ⟨k,nk⟩ := nu_pred_image_total_l I hU Z n
        have kw := (nat k).mpr ⟨n,hn,nk⟩
        obtain_dep ⟨q,hq,_⟩ := ZF.ordinalAddition_existsUnique nZ J a (nw₀.mem kw)
        exact ⟨q,Or.inr ⟨n,hn,k,nk,hx,hq⟩⟩
    · rintro ⟨q,h | ⟨n,hn,k,nk,hx,hq⟩⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨n,hn,hx⟩
  · intro q
    rw [ZF.ordinalAddition_mem_iff nZ J nw₀ ad]
    refine ⟨?_,?_⟩
    · rintro (qa | ⟨k,kw,hq⟩)
      · obtain_dep ⟨x,hx,xq⟩ := (head q).mp qa
        exact ⟨x,Or.inl ⟨hx,xq⟩⟩
      · obtain_dep ⟨n,hn,nk⟩ := (nat k).mp kw
        obtain_dep ⟨x,hx,_⟩ := ZF.ordinalAddition_existsUnique Z I Ω (ow.mem hn)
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
  · obtain_dep ⟨k,hk,kw⟩ := nw.1.1
    obtain_dep ⟨n,hn,nk⟩ := (nat k).mp kw
    have empty x (hx : M.mem x n) : False := by
      obtain_dep ⟨q,xq⟩ := nu_pred_image_total_l I hU Z x
      exact hk q ((nu_pred_image_member_l I hU xq nk).mpr hx)
    exact Or.inr ⟨n,hn,k,nk,(ZF.ordinalAddition_zero_iff Z I empty).mpr rfl,
      (ZF.ordinalAddition_zero_iff nZ J hk).mpr rfl⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CriticalSharpNSLabels
