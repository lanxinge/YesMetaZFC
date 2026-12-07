import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedAdvance

section _merged_0_CriticalPairedHistory
/-! # 全长实际迭代同时保留平稳调度和配对滤子决定 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF) in
/-- 原前缀的四张表逐项相容。每一后继增加一条真实配对记录。 -/
set_predicate Cl_pair_next_d / cl_pair_next_m (ω Ω z c κ J S A B g F r) in M using Z, Z.1, (ZF.modelsKP Z),
    (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪Co_next_d(ω,Ω,z,c,κ,J,S,F,r) ∧ ∀ i, esp_domain(i,F) → ∀ v : 6, rt_tuple_sat_l(v,r) →
    ∀ ξ, KP.succ0_sat_l(i,ξ) → ∃ U, rd_entry0_sat_l(i,U,v[4] ) ∧ cl_pair_bit_sat_l(z,A,B,g,ξ,v[3] ,v[4] ,U)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 实际替换及超限依赖选择收全配对历史。末表同时保留每一原 Ulam 请求和旧位决定。 -/
theorem cl_paired_history_l
    {ω Ω z c X R κ J P A B B₁ U D E₀ g : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P)
    (size : M.CardinalLessOrEqual I X ω) (iter : Co_iterable_d Z ω Ω z c κ J)
    (aX : M.mem A X) (bX : M.mem B X) (b₁X : M.mem B₁ X)
    (bp : Id_pos_d κ J B) (b₁p : Id_pos_d κ J B₁) (bdis : ∀ x, M.mem x B → ¬ M.mem x B₁)
    (gf : M.IsSetFunctionFromTo I g E₀ D) (earlier : ∀ i j, Rd_entry_d j i g → M.mem i j)
    (apart : ∀ i, M.mem i E₀ → ¬ M.mem i D)
    (kept : ∀ t W, Rd_entry_d t W U → M.MemberSubset W D)
    (dis : ∀ p q C D, Rd_entry_d p C U → Rd_entry_d q D U → p ≠ q → ∀ a, M.mem a C → ¬ M.mem a D)
    {S : M.Domain} (points : ∀ a, M.mem a E₀ → Cl_root_point_d CM ω z c κ J S a) :
    ∃ η F T Q G H E, M.SuccessorOf η Ω ∧
      M.IsRecursiveSequence I (Cl_pair_next_d Z ω Ω z c κ J U A B g) F η ∧
      Co_history_d Z ω Ω z c κ J U η T Q G H E ∧
      (∃ r, Rd_entry_d Ω r F ∧ Rt_tuple_d (fun i : Fin 6 => [η,T,Q,G,H,E].get i) r) ∧
      ∀ i ξ, M.mem i Ω → M.SuccessorOf i ξ →
        ∃ V, Rd_entry_d i V H ∧ Cl_pair_bit_d z A B g ξ G H V := by
  have lim := co_hartogs_omega_limit_l K hw hΩ
  let ρ : Env M 10 := ⟨fun i => [ω,Ω,z,c,κ,J,U,A,B,g].get i,fun _ => z⟩
  let φ : BinarySchema 10 := {
    code := closedₛ cl_pair_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 1) .newest }
  let extra (i G H : M.Domain) := ∀ ξ, M.SuccessorOf i ξ → ∃ V, Rd_entry_d i V H ∧ Cl_pair_bit_d z A B g ξ G H V
  have spec F r : φ.denote ρ F r ↔ Cl_pair_next_d Z ω Ω z c κ J U A B g F r :=
    readₛ cl_pair_next_sat_l Z ((ρ.push F).push r) ..
  obtain_dep ⟨η,F,T,Q,G,H,E,hη,run,hist,r,Ωr,cr⟩ := co_scheduled_history_schema_l CM hw lim zero root size φ ρ extra
    spec (fun _ _ ξ h => (zero ξ h.predecessor_mem).elim) (fun _ _ _ _ _ _ iΩ hist =>
      cl_paired_advance_l CM hw (ZFC.dc_l I CM hw) lim hΩ iΩ zero iter root aX bX b₁X bp b₁p bdis
        gf earlier apart kept dis points hist)
  have plain : M.IsRecursiveSequence I (Co_next_d Z ω Ω z c κ J U) F η := by
    refine ⟨run.1,fun i hi r ir => ?_⟩
    obtain_dep ⟨W,cut,h⟩ := run.2 i hi r ir
    exact ⟨W,cut,((spec W r).mp h).1⟩
  have full := co_next_read_l Z plain Ωr
  obtain_dep ⟨W,wF,v,cv,_,_,keep⟩ := full
  have eqv := rt_tuple_inj_l cv cr
  have op_eq : φ.denote ρ = Cl_pair_next_d Z ω Ω z c κ J U A B g := funext fun F => funext fun r => propext (spec F r)
  refine_pack ⟨η,F,T,Q,G,H,E,hη,op_eq ▸ run,hist,⟨r,Ωr,cr⟩,?_⟩
  intro i ξ iΩ si
  have iη := (hη i).mpr (Or.inl iΩ)
  obtain_dep ⟨t,it⟩ := (run.1.2.2 i).mp iη
  obtain_dep ⟨A,cut,q⟩ := run.2 i iη t it
  obtain_dep ⟨_,_,u,cu,su,old,_⟩ := co_next_read_l Z plain it
  have more := ((spec A t).mp q).2 i (run.1.restriction iη cut).2.2 u cu ξ si
  obtain_dep ⟨V,iV,decide⟩ := more
  have preserve : Co_keeps_d (u 0) (u 2) (u 3) (u 4) (u 5) Q G H E := by
    have h := keep i t ((wF.2 i t).mpr ⟨iΩ,it⟩) u cu
    rw [eqv] at h
    exact h
  have oi := old.1.order.ordinal
  have ξu := oi.transitive i su.predecessor_mem ξ si.predecessor_mem
  refine ⟨V,(preserve.2.2.1 i su.predecessor_mem V).mpr iV,?_⟩
  intro a ia
  obtain_dep ⟨b,p,q,W,x,y,ba,zp,zq,px,qy,bW,bit⟩ := decide a ia
  have aξ := earlier a ξ ia
  have au := oi.transitive ξ ξu a aξ
  have ob := KP.successor_isOrdinal K (oi.mem au) ba
  have bu := ordinal_down_l K ob oi (b := ξ) (fun w hw => ((ba w).mp hw).elim
    ((oi.mem ξu).transitive a aξ w) (fun e => (Z.1.eq_of_same_members w a e).symm ▸ aξ)) ξu
  exact_pack ⟨b,p,q,W,x,y,ba,(preserve.2.1 z a p au).mpr zp,(preserve.2.1 z ξ q ξu).mpr zq,
    px,qy,(preserve.2.2.1 b bu W).mpr bW,bit⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_CriticalPairedHistory

section _merged_1_CriticalPairedTerminal
/-! # 同一末映射同时对齐 NS 并比较两个集合像 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

variable (K₀ : M.Models KP) in
/-- 在实际俱乐部上比较两个集合。每个右侧指标均有原双射初段的实际序型证书。 -/
set_predicate Cl_canonical_match_d / cl_canonical_match_m (D γ π A B) in M using K₀ :=
  ⟪∀ i ∈ D, ∃ j, cl_otp_sat_l(i,γ,π,j) ∧ (i ∈ A ↔ j ∈ B)⟫

/-- (E2) 和 (E3) 共享同一个原根箭头、传递末行和实际 NS 迹。 -/
theorem cl_paired_terminal_l {ω Ω z c X R κ J P m NS A B B₁ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (meas : Measurable_d I m) (ns : Ns_ideal_d Ω NS)
    (root : Co_row_d Z ω c X R κ J P) (size : M.CardinalLessOrEqual I X ω)
    (iter : Co_iterable_d Z ω Ω z c κ J)
    (aX : M.mem A X) (sa : M.MemberSubset A κ) (bX : M.mem B X) (b₁X : M.mem B₁ X)
    (bp : Id_pos_d κ J B) (b₁p : Id_pos_d κ J B₁) (bdis : ∀ x, M.mem x B → ¬ M.mem x B₁) :
    ∃ γ π D D' E₀ f η T Q G H E U d Y R' r J' A' B',
      M.IsOrdinal γ ∧ M.IsSetBijectionFromTo I π Ω γ ∧ Oc_club_d Ω D ∧ Oc_club_d Ω D' ∧ M.MemberSubset D' D ∧
      M.IsSetBijectionFromTo I f D E₀ ∧ M.SuccessorOf η Ω ∧ Co_history_d Z ω Ω z c κ J U η T Q G H E ∧
      Rd_entry_d Ω d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y R' ∧
      It_map_d G z Ω r ∧ Rd_entry_d κ Ω r ∧ Rd_entry_d J J' r ∧ Rd_entry_d A A' r ∧ Rd_entry_d B B' r ∧
      M.MemberSubset A' Ω ∧ M.MemberSubset B' Ω ∧
      (∀ b, M.mem b J' ↔ M.mem b Y ∧ M.mem b NS) ∧
      (∀ a b, Rd_entry_d a b f → (M.mem a A' ↔ M.mem b B')) ∧ Cl_canonical_match_d D' γ π A' B' := by
  obtain_dep ⟨x,Bₛ,S,Δ,j,C,γ,π,D,E₀,f,g,L,W,U,_,_,_,oγ,πb,club,dc,e1,_,fb,gb,fg,pair,apart,dC,eC,points,
    prod,pow,uf,stat,dis⟩ := cl_root_paired_schedule_l CM wf hw hΩ zero meas ns root size iter
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,
    ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hΩ
  have earlier i j (ji : Rd_entry_d j i g) : M.mem i j := ((pair i j).mp ((fg i j).mpr ji)).2.2.1
  obtain_dep ⟨η,F,T,Q,G,H,E,hη,_,hist,_,bit⟩ := cl_paired_history_l CM hw hΩ zero root size iter aX bX b₁X bp b₁p bdis
    gb.1.1 earlier apart (fun i α ia => (stat i α ia).2) dis (fun a ha => points a (eC a ha))
  have full := hist
  obtain_dep ⟨diag,lin,zc,stages,_,_,hf,steps,limits,sched⟩ := hist
  have stage i (hi : M.mem i η) : ∃ d Y R', Rd_entry_d i d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y R' := by
    obtain_dep ⟨d,Y,R',id,tr,src,_⟩ := stages i hi
    exact_pack ⟨d,Y,R',id,tr,src⟩
  let hist₀ : Co_trans_history_d Z ω z c κ J η T Q G H := ⟨diag,lin,zc,stage,steps,limits,hf⟩
  have read i d Y R' (iΩ : M.mem i Ω) (id : Rd_entry_d i d Q) (src : Smem_d I d Y R') :=
    co_enum_read_l Z ((co_stage_read_l Z diag stages ((diag.model_domain i).mpr ⟨d,id⟩) id src).2 iΩ)
  obtain_dep ⟨d,Y,R',r,J',C₀,Ωd,tr,src,zr,kΩ,jJ,_,nsTrace⟩ := co_history_terminal_ns_l Z hw wΩ hΩ reg
    hη.predecessor_mem ns diag lin zero zc root.model root.transitive root.kappa_mem root.limit.1 root.ideal_mem root.ideal
    stage (fun i d Y R' hi id src => (read i d Y R' hi id src).1) (fun i d Y R' hi id src => (read i d Y R' hi id src).2)
    steps limits sched prod (fn0_function_l K uf).2.1 (fun i a ia => (stat i a ia).1)
  have endMap := diag.elementary z Ω r c X R d Y R' zr zc Ωd root.model.1 src.1
  obtain_dep ⟨A',_,aA⟩ := endMap.1.1.2.2 A aX
  obtain_dep ⟨B',_,bB⟩ := endMap.1.1.2.2 B bX
  have aΩ := (endMap.subset_l Z hw root.transitive tr root.model src aA kΩ).mp sa
  have bΩ := (endMap.subset_l Z hw root.transitive tr root.model src bB kΩ).mp bp.1
  have successorBelow {a b : M.Domain} (ha : M.mem a Ω) (sab : M.SuccessorOf b a) : M.mem b Ω := by
    obtain_dep ⟨e,eΩ,ae⟩ := reg.isLimitOrdinal.2.2 a ha
    exact ordinal_down_l K (KP.successor_isOrdinal K (hΩ.1.mem ha) sab) hΩ.1 (b := e)
      (fun x hx => ((sab x).mp hx).elim ((hΩ.1.mem eΩ).transitive a ae x)
        (fun eq => (Z.1.eq_of_same_members x a eq).symm ▸ ae)) eΩ
  have memberAt {i k p U V V' a : M.Domain} (iC : M.mem i C) (sk : M.SuccessorOf k i) (kU : Rd_entry_d k U H)
      (zp : It_map_d G z i p) (Va : Rd_entry_d V a p) (vV : Rd_entry_d V V' r)
      (vX : M.mem V X) (sub : M.MemberSubset V κ) : M.mem i V' ↔ M.mem a U := by
    have iΩ := club.1.1 i iC
    have kΩ := successorBelow iΩ sk
    have iη := (hη i).mpr (Or.inl iΩ)
    have kη := (hη k).mpr (Or.inl kΩ)
    obtain_dep ⟨p',zp',ki⟩ := (points i iC).2.2.1 hist₀ iη
    have kp : Rd_entry_d κ i p := diag.map_unique_l Z zp' zp ▸ ki
    obtain_dep ⟨e,M₀,R₀,ie,tr₀,src₀⟩ := stage i iη
    have map := diag.elementary z i p c X R e M₀ R₀ zp zc ie root.model.1 src₀.1
    obtain_dep ⟨W,_,pW⟩ := map.1.1.2.2 P root.power_mem
    have ak := map.member_l I Z hw root.model src₀ Va pW
    have av := ak.mp ((root.power V).mpr ⟨vX,sub⟩)
    obtain_dep ⟨q,iq⟩ := diag.map_l Z (lin i Ω hη.predecessor_mem iΩ)
    have m₀ := diag.elementary i Ω q e M₀ R₀ d Y R' iq ie Ωd src₀.1 src.1
    obtain_dep ⟨y,_,ay⟩ := m₀.1.1.2.2 a (map.1.1.output_mem_of_pairMember Va)
    have eq := endMap.1.1.1.2 V y V' (diag.comp z i Ω p q r zp iq zr V a y Va ay) vV
    obtain_dep ⟨U',kU',_,seed⟩ := co_history_terminal_filter_l Z hw diag lin zero zc root stage steps limits
      i k Ω p q i W sk zp iq (lin i k kη sk.predecessor_mem) (lin k Ω hη.predecessor_mem kΩ) kp pW
    have eqU := steps.1.2 k U' U kU' kU
    exact eq ▸ eqU ▸ seed a y av ay
  have e2 a b (ab : Rd_entry_d a b f) : M.mem a A' ↔ M.mem b B' := by
    have bC := ((pair a b).mp ab).2.1
    have aC := dC a (fb.1.1.input_mem_of_pairMember ab)
    obtain_dep ⟨k,_,sk⟩ := KP.ordinal_successor_l K (hΩ.1.mem (club.1.1 b bC))
    obtain_dep ⟨U,kU,mark⟩ := bit k b (successorBelow (club.1.1 b bC) sk) sk
    obtain_dep ⟨l,p,q,V,u,v,sl,zp,zq,Au,Bv,lV,decide⟩ := mark a ((fg a b).mp ab)
    exact (memberAt aC sl lV zp Au aA aX sa).trans (decide.trans (memberAt bC sk kU zq Bv bB bX bp.1).symm)
  obtain_dep ⟨D₁,d₁,agree⟩ := e1
  obtain_dep ⟨D',dc',read'⟩ := oc_inter_club_l I Z hw wΩ reg dc d₁
  refine_pack ⟨γ,π,D,D',E₀,f,η,T,Q,G,H,E,U,d,Y,R',r,J',A',B',oγ,πb,dc,dc',fun i hi => ((read' i).mp hi).1,
    fb,hη,full,Ωd,tr,src,zr,kΩ,jJ,aA,bB,aΩ,bΩ,nsTrace,e2,?_⟩
  intro i hi
  obtain ⟨id,id₁⟩ := (read' i).mp hi
  obtain_dep ⟨a,ia,ot⟩ := agree i id₁
  exact ⟨a,ot,e2 i a ((pair i a).mpr ⟨id,ia⟩)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CriticalPairedTerminal
