import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNSLabels

/-! # 原 NS 后继函数类的实际序数项截口 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 沿第一个不可数指标限制原枚举。它的非零极限闭点固定于原枚举。 -/
private theorem cl_ind_fixed_club_l (Z : M.Models ZF) {ω Ω κ K₀ j : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (oκ : M.IsOrdinal κ) (Ωκ : M.mem Ω κ)
    (jb : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j κ K₀)
    (normal : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) j κ)
    (small : ∀ i a, M.mem i Ω → Rd_entry_d i a j → M.mem a Ω) :
    ∃ D, Oc_club_d Ω D ∧ ∀ i, M.mem i D → Rd_entry_d i i j := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain_dep ⟨F,fs⟩ := ZF.exists_restriction Z I j Ω
  have ff := fs.isSetFunctionFromTo jb.1.1 (oκ.transitive Ω Ωκ)
  have Fn : Fn0_d Ω Ω F := fn0_of_function_l K ⟨ff.1,ff.2.1,fun i hi =>
    (ff.2.2 i hi).imp fun a ha => ⟨small i a hi ((fs.2 i a).mp ha.2).2,ha.2⟩⟩
  have bound {α q : M.Domain} (aΩ : M.mem α Ω) (qf : Fn0_d α Ω q) :
      ∃ β, M.mem β Ω ∧ ∀ i a, Rd_entry_d i a q → M.mem a β := by
    let F := fn0_function_l K qf
    obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction Z I F.1 F.2.1
    obtain_dep ⟨β,bΩ,bnd⟩ := (reg.range_bounded_of_domain_mem Z I aΩ F ran).exists_bound
    obtain_dep ⟨d,dΩ,bd⟩ := reg.isLimitOrdinal.2.2 β bΩ
    exact ⟨d,dΩ,fun i a ia => (bnd a ((ran a).mpr ⟨i,ia⟩)).elim
      (fun e => e.symm ▸ bd) (fun ab => (reg.isCardinal.1.mem dΩ).transitive β bd a ab)⟩
  obtain_dep ⟨D,club,read⟩ := cl_function_club_l K (ZF.separates_l Z) hw wΩ reg.isLimitOrdinal
    (fun h r => bound h r) Fn
  refine ⟨D,club,?_⟩
  intro i hi
  obtain_dep ⟨iΩ,il,closed⟩ := (read i).mp hi
  have iκ := oκ.transitive Ω Ωκ i iΩ
  obtain_dep ⟨a,_,ia⟩ := jb.1.1.2.2 i iκ
  obtain_dep ⟨r,A,hr,hA,un⟩ := normal.2.2 i iκ a ⟨il,ia⟩
  have sub : M.MemberSubset a i := by
    intro z hz
    obtain_dep ⟨b,bA,zb⟩ := (un z).mp hz
    obtain_dep ⟨u,ub⟩ := (hA b).mp bA
    obtain_dep ⟨ui,uj⟩ := (hr.2 u b).mp ub
    have uΩ := reg.isCardinal.1.transitive i iΩ u ui
    exact il.1.transitive b (closed u b ui ((fs.2 u b).mpr ⟨uΩ,uj⟩)) z zb
  have lower := nm_no_drop_l I Z oκ jb.1.1 (fun u v x y uv ux vy => normal.1.2 u
    (jb.1.1.input_mem_of_pairMember ux) v (jb.1.1.input_mem_of_pairMember vy) uv x y ux vy) i a ia
  rcases (normal.1.1.2 i iκ a ia).trichotomy Z.1 il.1 (KP.difference_exists_d K) (KP.intersection_exists_d K a i) with eq | lt | gt
  · exact (Z.1.eq_of_same_members a i eq) ▸ ia
  · exact (lower lt).elim
  · exact (KP.mem_irrefl_d K i (sub i gt)).elim

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

variable (z : M.Models ZF) in
private set_predicate Cl_em_index_d / cl_em_index_m (ω κ j s a) in M using
    (kp_pair_l (ZF.modelsKP z)), z.1 :=
  ⟪∃ θ β, Formula.satisfies_isSuccessor_iff(θ,s) ∧ Formula.satisfies_isOrdinalAddition_iff(β,s,ω) ∧
    θ ∈ β ∧ β ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(β) ∧
    rd_entry0_sat_l(s,s,j) ∧ rd_entry0_sat_l(θ,a,j)⟫

/-- 同一个测度源的常值像给出后继函数类以下的全部序数。其参数只取自
    恒等类加 ω 长的实际初段，序数图逐项保持并反映成员关系。 -/
noncomputable def Cl_ns_em_window_d {Ω : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U)
    (ω c X B κ e H j θ₀ ℓ : M.Domain) (s f : Nu_rep_m I Ω) : Prop :=
  let N := nu_pred_structure_l I hU Z
  let nZ := ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)
  let a := nu_pred_class_l I hU s
  let b := nu_pred_class_l I hU f
  ∃ w d Y A k e' j' H' R' : N.Domain,
    Nu_pred_image_d I hU ω w ∧ Nu_pred_image_d I hU c d ∧ Nu_pred_image_d I hU X Y ∧
    Nu_pred_image_d I hU B A ∧ Nu_pred_image_d I hU κ k ∧ Nu_pred_image_d I hU e e' ∧ Nu_pred_image_d I hU j j' ∧
    Nu_pred_image_d I hU H H' ∧
    N.IsOmega w ∧ Ep_window_source_d nZ w d Y A k e' H' R' ∧
    (∀ q, N.mem q A ↔ ∃ x, M.mem x B ∧ Nu_pred_image_d I hU x q) ∧
    (∀ n, N.mem n w ↔ ∃ m, M.mem m ω ∧ Nu_pred_image_d I hU m n) ∧
    (∀ n, N.mem n w → ∃ m, Num_d m n) ∧
    (∀ a l F r, Sformula_d (kp_pair_l (ZF.modelsKP nZ)) w a l F r →
        ∃ b j G t, Sformula_d I ω b j G t ∧ Nu_pred_image_d I hU b a) ∧
    ∃ θ β V p P g,
      N.SuccessorOf θ a ∧ N.IsOrdinalAddition (kp_pair_l (ZF.modelsKP nZ)) β a w ∧ N.mem θ β ∧ N.mem β k ∧
      N.IsLimitOrdinal β ∧ Rd_entry_d a a j' ∧ Rd_entry_d θ b j' ∧ Rd_entry_d θ p e' ∧
      (∀ x, N.mem x V ↔ N.mem x A ∨ ∃ i, N.mem i β ∧ Rd_entry_d i x e') ∧
      (∀ x, N.mem x P ↔ N.mem x p ∧ Et_seed_eval_d (kp_pair_l (ZF.modelsKP nZ)) w d Y A V x) ∧
      N.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP nZ)) g P b ∧
      (∀ x y ξ ζ, Rd_entry_d x ξ g → Rd_entry_d y ζ g → (N.mem x y ↔ N.mem ξ ζ)) ∧
      ∃ F E : M.Domain → N.Domain → Prop,
        (∀ x, M.mem x ℓ ↔ ∃ y, F x y) ∧ (∀ y, N.mem y β ↔ ∃ x, F x y) ∧
        (∀ x y q r, F x q → F y r → (N.mem q r ↔ M.mem x y)) ∧ F Ω a ∧ F θ₀ θ ∧
        (∀ x q, E x q ↔ (M.mem x B ∧ Nu_pred_image_d I hU x q) ∨
          ∃ i k, F i k ∧ Rd_entry_d i x e ∧ Rd_entry_d k q e') ∧
        (∀ x, (M.mem x B ∨ ∃ i, M.mem i ℓ ∧ Rd_entry_d i x e) ↔ ∃ q, E x q) ∧
        (∀ q, N.mem q V ↔ ∃ x, E x q)

/-- 比较的两张序数图来自同一原测度源及其原始超幂像。地面图的值域为 γ，
    原始商中的图以实际后继函数类为整个值域。 -/
noncomputable def Cl_ns_em_pair_d {Ω : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U)
    (ω B κ j θ ℓ γ : M.Domain) (s f : Nu_rep_m I Ω) : Prop :=
  ∃ X c R e H V b P h,
    Ep_window_source_d Z ω c X B κ e H R ∧
    Rd_entry_d θ b e ∧ (∀ x, M.mem x V ↔ M.mem x B ∨ ∃ i, M.mem i ℓ ∧ Rd_entry_d i x e) ∧
    (∀ x, M.mem x P ↔ M.mem x b ∧ Et_seed_eval_d I ω c X B V x) ∧ M.IsSetBijectionFromTo I h P γ ∧
    (∀ x y ξ ζ, Rd_entry_d x ξ h → Rd_entry_d y ζ h → (M.mem x y ↔ M.mem ξ ζ)) ∧
    Cl_ns_em_window_d CM hU ω c X B κ e H j θ ℓ s f

/-- 正规泛型包含原枚举的极限不动点俱乐部。先识别下一点的实际指标，再将同源
    全内部项截口沿 Łoś 送入已有的原始商。 -/
theorem cl_ns_em_window_l {ω Ω κ c X B e j θ₀ ℓ H R₀ K₀ C J Q R : M.Domain} {U : M.Domain → Prop}
    (hU : Nu_filter_d Ω U) {s f : Nu_rep_m I Ω}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I Ω) (wΩ : M.mem ω Ω) (oκ : M.IsOrdinal κ) (Ωκ : M.mem Ω κ)
    (jb : M.IsSetBijectionFromTo I j κ K₀) (normal : M.IsNormalOrdinalSequence I j κ)
    (small : ∀ i a, M.mem i Ω → Rd_entry_d i a j → M.mem a Ω)
    (Cread : ∀ a, M.mem a C ↔ M.mem a K₀ ∧ M.mem a Ω)
    (diag : ∀ i, M.mem i Ω → Rd_entry_d i i s.graph)
    (fr : ∀ i b, Rd_entry_d i b f.graph ↔ M.mem i Ω ∧ Cl_ind_next_d C i b)
    (win : Ep_ordinal_windows_d Z ω c X B B κ e j)
    (src : Ep_window_source_d Z ω c X B κ e H R₀) (smallB : M.CardinalLessOrEqual I B ω)
    (standard : Omega_std_d ω)
    (sumℓ : M.IsOrdinalAddition I ℓ Ω ω) (ℓκ : M.mem ℓ κ) (θℓ : M.mem θ₀ ℓ) (s₀ : M.SuccessorOf θ₀ Ω)
    (seed : let N := nu_pred_structure_l I hU Z
      N.IsOrdinal (nu_pred_class_l I hU s) ∧
      ∀ q, N.mem q (nu_pred_class_l I hU s) ↔ ∃ x, M.mem x Ω ∧ Nu_pred_image_d I hU x q)
    (ns : Ns_ideal_d Ω J) (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) : Cl_ns_em_window_d CM hU ω c X B κ e H j θ₀ ℓ s f := by
  let N := nu_pred_structure_l I hU Z
  let nZ := ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)
  have oΩ := reg.isCardinal.1
  obtain_dep ⟨D,dD,fixed⟩ := cl_ind_fixed_club_l Z hw wΩ reg oκ Ωκ jb normal small
  have dU := cl_ns_club_l K (ns_is_ideal_l I Z hw wΩ reg ns) ns pos order gen dD
  have index i a (hi : M.mem i D) (ia : Rd_entry_d i a f.graph) : Cl_em_index_d Z ω κ j i a := by
    have iΩ := dD.1.1 i hi
    have iκ := oκ.transitive Ω Ωκ i iΩ
    obtain_dep ⟨β,sum,bl,iβ,bΩ,_⟩ := ZF.oa_omega_bound_l Z I hw reg.isLimitOrdinal reg wΩ iΩ
    obtain_dep ⟨θ,oθ,succ⟩ := KP.ordinal_successor_l K (oΩ.mem iΩ)
    obtain_dep ⟨t,tβ,it⟩ := bl.2.2 i iβ
    have θβ := ordinal_down_l K oθ bl.1 (b := t) (fun x hx => ((succ x).mp hx).elim
      ((bl.1.mem tβ).transitive i it x) (fun eq => (Z.1.eq_of_same_members x i eq).symm ▸ it)) tβ
    have θΩ := oΩ.transitive β bΩ θ θβ
    have θκ := oκ.transitive Ω Ωκ θ θΩ
    obtain_dep ⟨b,bK,θb⟩ := jb.1.1.2.2 θ θκ
    have i_b := normal.1.2 i iκ θ θκ succ.predecessor_mem i b (fixed i hi) θb
    have next : Cl_ind_next_d C i b := by
      refine ⟨(Cread b).mpr ⟨bK,small θ b θΩ θb⟩,i_b,?_⟩
      intro d db dC id
      obtain_dep ⟨u,uκ,ud⟩ := jb.2 d ((Cread d).mp dC).1
      rcases oκ.wellOrder.linear.compare u uκ θ θκ with eq | lt | gt
      · exact KP.mem_irrefl_d K b ((jb.1.1.1.2 θ d b (Z.1.eq_of_same_members u θ eq ▸ ud) θb) ▸ db)
      · rcases (succ u).mp lt with ui | e
        · have di := normal.1.2 u uκ i iκ ui d i ud (fixed i hi)
          exact KP.mem_irrefl_d K i ((oΩ.mem iΩ).transitive d di i id)
        · exact KP.mem_irrefl_d K i ((jb.1.1.1.2 i d i (Z.1.eq_of_same_members u i e ▸ ud) (fixed i hi)) ▸ id)
      · have bd := normal.1.2 θ θκ u uκ gt b d θb ud
        exact KP.mem_irrefl_d K d ((oΩ.mem ((Cread d).mp dC).2).transitive b bd d db)
    have eq : a = b := by
      have old := ((fr i a).mp ia).2
      rcases oΩ.wellOrder.linear.compare a ((Cread a).mp old.1).2 b ((Cread b).mp next.1).2 with e | lt | gt
      · exact Z.1.eq_of_same_members a b e
      · exact (next.2.2 a lt old.1 old.2.1).elim
      · exact (old.2.2 b gt next.1 next.2.1).elim
    exact_pack ⟨θ,β,succ,sum,θβ,oκ.transitive Ω Ωκ β bΩ,bl,fixed i hi,eq.symm ▸ θb⟩
  obtain ⟨w,hw₀⟩ := nu_const_exists_l I Z (κ := Ω) ω
  obtain_dep ⟨d,hd⟩ := nu_const_exists_l I Z (κ := Ω) c
  obtain_dep ⟨Y,hY⟩ := nu_const_exists_l I Z (κ := Ω) X
  obtain_dep ⟨A,hA⟩ := nu_const_exists_l I Z (κ := Ω) B
  obtain_dep ⟨k,hk⟩ := nu_const_exists_l I Z (κ := Ω) κ
  obtain_dep ⟨v,hv⟩ := nu_const_exists_l I Z (κ := Ω) e
  obtain_dep ⟨l,hl⟩ := nu_const_exists_l I Z (κ := Ω) j
  obtain_dep ⟨rH,hH⟩ := nu_const_exists_l I Z (κ := Ω) H
  obtain_dep ⟨rR,hR⟩ := nu_const_exists_l I Z (κ := Ω) R₀
  let a := nu_pred_class_l I hU s
  let b := nu_pred_class_l I hU f
  let r : Fin 5 → Nu_rep_m I Ω := Fin.cases w (Fin.cases k (Fin.cases l (Fin.cases s fun _ => f)))
  let τ : Env N 5 := ⟨fun i => nu_pred_class_l I hU (r i),fun _ => a⟩
  let ψ : Formula 1 5 := cl_em_index_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have sat := (nu_pred_project_l hU CM ψ (cl_em_index_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) r τ (fun _ => rfl) Ω).mpr (by
    refine ⟨D,dU,?_⟩
    intro i hi
    have iΩ := dD.1.1 i hi
    obtain_dep ⟨y,iy⟩ := (f.domain i).mp iΩ
    let p : Fin 5 → M.Domain := Fin.cases ω (Fin.cases κ (Fin.cases j (Fin.cases i fun _ => y)))
    exact ⟨p,Fin.cases (hw₀ i iΩ) (Fin.cases (hk i iΩ) (Fin.cases (hl i iΩ) (Fin.cases (diag i iΩ) fun _ => iy))),
      (cl_em_index_sat_l Z (⟨p,fun _ => Ω⟩ : Env M 5) ..).mpr (index i y hi iy)⟩)
  obtain_dep ⟨θ,β,succ,sum,θβ,bk,bl,aa,θb⟩ := (cl_em_index_sat_l nZ τ ..).mp sat
  let t : Fin 7 → Nu_rep_m I Ω := Fin.cases w (Fin.cases d (Fin.cases Y (Fin.cases A (Fin.cases k (Fin.cases v fun _ => l)))))
  let ρ : Env M 7 := ⟨Fin.cases ω (Fin.cases c (Fin.cases X (Fin.cases B (Fin.cases κ (Fin.cases e fun _ => j))))),fun _ => ω⟩
  let η : Env N 7 := ⟨fun i => nu_pred_class_l I hU (t i),fun _ => a⟩
  let φ : Formula 1 7 := ep_ordinal_windows_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have ims i : Nu_pred_image_d I hU (ρ.bound i) (η.bound i) := by
    refine ⟨t i,?_,rfl⟩
    exact Fin.cases hw₀ (Fin.cases hd (Fin.cases hY (Fin.cases hA (Fin.cases hk (Fin.cases hv fun _ => hl))))) i
  have pass := (nu_pred_elementary_l hU CM φ (ep_ordinal_windows_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)
    ρ η ims).mpr ((ep_ordinal_windows_sat_l Z ρ ..).mpr win)
  have nwin := (ep_ordinal_windows_sat_l nZ η ..).mp pass
  obtain_dep ⟨V,Vread,chart⟩ := nwin β bk bl
  obtain_dep ⟨p,P,g,θp,Pread,iso,mem⟩ := chart θ θβ b θb
  have imgW : Nu_pred_image_d I hU ω (nu_pred_class_l I hU w) := ⟨w,hw₀,rfl⟩
  obtain_dep ⟨nw,nat,codes⟩ := cl_ns_syntax_l CM hU s hw wΩ seed _ imgW
  have std' n (hn : N.mem n (nu_pred_class_l I hU w)) : ∃ m, Num_d m n := by
    obtain_dep ⟨k,hk,kn⟩ := (nat n).mp hn
    obtain_dep ⟨m,km⟩ := standard k hk
    exact ⟨m,(cl_ns_num_l CM hU kn).mpr km⟩
  obtain_dep ⟨F,Fto,Ffrom,Fmem,FΩ⟩ := cl_ns_em_labels_l CM hU s hw oΩ sumℓ _ β nw seed.1 sum seed.2 nat
  let σ : Env M 8 := ⟨Fin.cases ω (Fin.cases c (Fin.cases X (Fin.cases B
    (Fin.cases κ (Fin.cases e (Fin.cases H fun _ => R₀)))))),fun _ => ω⟩
  let σ' : Env N 8 := ⟨fun i => nu_pred_class_l I hU
    (Fin.cases w (Fin.cases d (Fin.cases Y (Fin.cases A (Fin.cases k (Fin.cases v (Fin.cases rH fun _ => rR)))))) i),fun _ => a⟩
  let srcφ := ep_window_source_m (.bound (0 : Fin 8)) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have src' := (ep_window_source_sat_l nZ σ' ..).mp ((nu_pred_elementary_l hU CM srcφ
    (ep_window_source_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) σ σ'
    (Fin.cases ⟨w,hw₀,rfl⟩ (Fin.cases ⟨d,hd,rfl⟩ (Fin.cases ⟨Y,hY,rfl⟩ (Fin.cases ⟨A,hA,rfl⟩
    (Fin.cases ⟨k,hk,rfl⟩ (Fin.cases ⟨v,hv,rfl⟩ (Fin.cases ⟨rH,hH,rfl⟩ fun _ => ⟨rR,hR,rfl⟩)))))))).mpr
    ((ep_window_source_sat_l Z σ ..).mpr src))
  obtain ⟨r,θr⟩ := (Fto θ₀).mp θℓ
  have rβ := (Ffrom r).mpr ⟨θ₀,θr⟩
  have aβ := (Ffrom a).mpr ⟨Ω,FΩ⟩
  have step : N.SuccessorOf r a := by
    intro q
    constructor
    · intro qr
      obtain_dep ⟨i,iq⟩ := (Ffrom q).mp (bl.1.transitive r rβ q qr)
      rcases (s₀ i).mp ((Fmem i θ₀ q r iq θr).mp qr) with h | eq
      · exact Or.inl ((Fmem i Ω q a iq FΩ).mpr h)
      · have iΩ := Z.1.eq_of_same_members i Ω eq
        subst i
        rcases bl.1.wellOrder.linear.compare q ((Ffrom q).mpr ⟨Ω,iq⟩) a aβ with e | lt | gt
        · exact Or.inr e
        · exact (KP.mem_irrefl_d K Ω ((Fmem Ω Ω q a iq FΩ).mp lt)).elim
        · exact (KP.mem_irrefl_d K Ω ((Fmem Ω Ω a q FΩ iq).mp gt)).elim
    · rintro (qa | eq)
      · obtain_dep ⟨i,iq⟩ := (Ffrom q).mp (bl.1.transitive a aβ q qa)
        exact (Fmem i θ₀ q r iq θr).mpr ((s₀ i).mpr (Or.inl ((Fmem i Ω q a iq FΩ).mp qa)))
      · exact (nZ.1.eq_of_same_members q a eq).symm ▸ (Fmem Ω θ₀ a r FΩ θr).mpr s₀.predecessor_mem
  have marked := (nZ.1.eq_of_same_members r θ (fun q => (step q).trans (succ q).symm)) ▸ θr
  let A' := nu_pred_class_l I hU A
  let E' := nu_pred_class_l I hU v
  have bases := cl_ns_bounded_const_l CM hU s wΩ smallB seed A' ⟨A,hA,rfl⟩
  let E (x : M.Domain) (q : N.Domain) := (M.mem x B ∧ Nu_pred_image_d I hU x q) ∨
    ∃ i k, F i k ∧ Rd_entry_d i x e ∧ Rd_entry_d k q E'
  refine_pack ⟨_,_,_,_,_,_,_,_,_,⟨w,hw₀,rfl⟩,⟨d,hd,rfl⟩,⟨Y,hY,rfl⟩,⟨A,hA,rfl⟩,⟨k,hk,rfl⟩,⟨v,hv,rfl⟩,⟨l,hl,rfl⟩,⟨rH,hH,rfl⟩,
    nw,src',bases,nat,std',codes,θ,β,V,p,P,g,succ,sum,θβ,bk,bl,aa,θb,θp,Vread,Pread,iso,mem,F,E,Fto,Ffrom,Fmem,FΩ,marked,fun _ _ => Iff.rfl,?_,?_⟩
  · intro x
    refine ⟨?_,?_⟩
    · rintro (h | ⟨i,hi,ix⟩)
      · obtain_dep ⟨q,xq⟩ := nu_pred_image_total_l I hU Z x
        exact ⟨q,Or.inl ⟨h,xq⟩⟩
      · obtain_dep ⟨r,ir⟩ := (Fto i).mp hi
        have rβ := (Ffrom r).mpr ⟨i,ir⟩
        have rκ := src'.2.2.2.2.2.2.2.1.1.1.1.transitive β bk r rβ
        obtain_dep ⟨q,_,rq⟩ := src'.2.2.2.2.2.2.1.1.1.2.2 r rκ
        exact ⟨q,Or.inr ⟨i,r,ir,ix,rq⟩⟩
    · rintro ⟨q,h | ⟨i,r,ir,ix,_⟩⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨i,(Fto i).mpr ⟨r,ir⟩,ix⟩
  · intro q
    refine (Vread q).trans ⟨?_,?_⟩
    · rintro (h | ⟨r,hr,rq⟩)
      · obtain_dep ⟨x,hx,xq⟩ := (bases q).mp h
        exact ⟨x,Or.inl ⟨hx,xq⟩⟩
      · obtain_dep ⟨i,ir⟩ := (Ffrom r).mp hr
        obtain_dep ⟨x,_,ix⟩ := src.2.2.2.2.2.2.1.1.1.2.2 i (oκ.transitive ℓ ℓκ i ((Fto i).mpr ⟨r,ir⟩))
        exact ⟨x,Or.inr ⟨i,r,ir,ix,rq⟩⟩
    · rintro ⟨x,h | ⟨i,r,ir,ix,rq⟩⟩
      · exact Or.inl ((bases q).mpr ⟨x,h⟩)
      · exact Or.inr ⟨r,(Ffrom r).mpr ⟨i,ir⟩,rq⟩

end YesMetaZFC.SetTheory.Pmax
