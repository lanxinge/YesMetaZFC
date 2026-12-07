import YesMetaZFC.SetTheory.Pmax.Condition.FamilyHistory
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationHistory
import YesMetaZFC.SetTheory.Pmax.Condition.OrderTransport
import YesMetaZFC.SetTheory.Pmax.Parameter.PreparedStage

/-! # 同一准备扩张中的原史加强见证与全部参数正确性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Descriptive Relative LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 准备后的实际小模型、内部原史档案和固定参数迹。
    每条输入史的目标箭头明确来自该史的原腿及其坍塌同构。 -/
structure Co_prepared_q_d (ω Ω A z X p₀ archive x : M.Domain) (v : Fin 29 → M.Domain) where
  D : M.Domain
  c : M.Domain
  R : M.Domain
  src : Smem_d I c D R
  transitive : M.TransitiveSet D
  count : M.CardinalLessOrEqual I D ω
  theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_cut_axiom_d
  kpD : (smdl_structure_l I (R := R) src.1.2.1).Models KP
  w : (smdl_structure_l I (R := R) src.1.2.1).Domain
  k : (smdl_structure_l I (R := R) src.1.2.1).Domain
  a : (smdl_structure_l I (R := R) src.1.2.1).Domain
  J : (smdl_structure_l I (R := R) src.1.2.1).Domain
  omega_eq : w.val = ω
  height_eq : k.val = v 18
  parameter_eq : a.val = v 27
  omega : (smdl_structure_l I (R := R) src.1.2.1).IsOmega w
  height : (smdl_structure_l I (R := R) src.1.2.1).IsHartogsNumber (kp_pair_l kpD) k w
  circle : Co_zfc_circle_d (kp_pair_l kpD) k
  ma : Formula.satisfies (⟨Fin.cases w (fun _ => k),fun _ => w⟩ :
    Env (smdl_structure_l I (R := R) src.1.2.1) 2) co_prepared_ma_m
  ns : Ns_ideal_d k J
  ideal : Id_ideal_d k J
  nonprincipal : Id_nonprincipal_d k J
  normal : Id_normal_d k J
  precipitous : Id_precipitous_d w k J
  row : ∃ P, Co_row_d Z ω c D R k.val J.val P
  iterable : Co_iterable_d Z ω Ω z c k.val J.val
  parameter : ∃ hx : M.mem x D, Co_parameter_witness_d kpD w k a ⟨x,hx⟩
  code : ∃ q, Rt_tuple_d (fun i : Fin 3 => [D,J.val,a.val].get i) q
  original_code : Rt_tuple_d (fun i : Fin 3 => [X,v 10,v 26].get i) p₀
  original : Kh_counted_in_d D ω p₀
  history : ∃ (p : (smdl_structure_l I (R := R) src.1.2.1).Domain)
      (w : Fin 29 → (smdl_structure_l I (R := R) src.1.2.1).Domain),
    p.val = archive ∧ (∀ i, (w i).val = v i) ∧ Rt_tuple_d w p ∧ Co_c1_cert0_d kpD w
  archive_omega : v 1 = ω
  support : M.TransitiveSet (v 28) ∧ (∀ i : Fin 9, M.mem (co_fixed_slots_l v i) (v 28)) ∧ M.mem p₀ (v 28) ∧
    ∃ g, M.mem g D ∧ M.IsSetInjectionFromTo I g (v 28) ω
  program : M.IsCartesianProduct I (v 17) ω ω ∧ M.IsCartesianProduct I (v 2) ω (v 17) ∧ Scode_d I ω (v 3)
  diagram : It_diagram_d I ω (v 4) (v 5) (v 6) (v 7)
  linear : ∀ i j, M.mem j (v 4) → M.mem i j → Rd_entry_d i j (v 5)
  successors : Il_input_successors_d Z ω (v 4) (v 6) (v 7) z (v 9) (v 10) (v 11)
  limits : Il_input_limits_d Z (v 4) (v 6) (v 7)
  arrow : M.mem (v 23) D
  last : It_map_d (v 7) z k.val (v 23)
  elementary : Smap_d I ω (v 25) (v 20) X (v 21) (v 23)
  critical_image : Rd_entry_d (v 9) k.val (v 23)
  parameter_image : Rd_entry_d (v 26) a.val (v 23)
  trace : Co_ns_trace0_d (v 24) (v 21) J.val
  A₀ : M.Domain
  A_mem : M.mem A₀ D
  A_trace : ∀ x, M.mem x A₀ ↔ M.mem x A ∧ M.mem x D
  stages : ∀ α T Q G H i, (∀ u, M.mem u α → u = Ω ∨ M.mem u Ω) →
    It_diagram_d I ω α T Q G → (∀ j k, M.mem k α → M.mem j k → Rd_entry_d j k T) →
    Rd_entry_d z c Q → Il_input_successors_d Z ω α Q G z k.val J.val H → Il_input_limits_d Z α Q G →
    M.mem i α → ∃ D' d' S' k' A',
      M.TransitiveSet D' ∧ Smem_d I d' D' S' ∧ Smap_d I ω c d' D D' k' ∧
      Il_collapsed_leg_d I ω z i Q G d' D' k' ∧
      M.mem A' D' ∧ Rd_entry_d A₀ A' k' ∧ (∀ x, M.mem x A' ↔ M.mem x A ∧ M.mem x D') ∧
      ∀ n (φ : Kh_form_m n) (v : Fin n → M.Domain), (∀ i, Kh_counted_in_d D' ω (v i)) →
        (Kh_truth_d A' (Kh_counted_in_d D' ω) φ v ↔ Kh_truth_d A (Hmem_d I Ω) φ v)

/-- 同一实际 T 的条件性质，随其三元组编码交付。 -/
noncomputable def Co_prepared_q_d.condition_l {ω Ω A z X p₀ s x p : M.Domain} {v : Fin 29 → M.Domain}
    (q : Co_prepared_q_d CM ω Ω A z X p₀ s x v)
    (code : Rt_tuple_d (fun i : Fin 3 => [q.D,q.J.val,q.a.val].get i) p) : Co_pmax_condition_d Z ω Ω z p where
  D := q.D
  c := q.c
  R := q.R
  src := q.src
  transitive := q.transitive
  count := q.count
  kpD := q.kpD
  w := q.w
  k := q.k
  J := q.J
  a := q.a
  omega_eq := q.omega_eq
  omega := q.omega
  height := q.height
  circle := q.circle
  ma := q.ma
  ideal := q.ideal
  bounded := q.row.elim fun _ h => h.bounded
  normal := q.normal
  iterable := q.iterable
  parameter := q.parameter.elim fun m h => ⟨⟨x,m⟩,h⟩
  code := code

theorem Co_prepared_q_d.archive_read_l {ω Ω A z X p₀ s x : M.Domain} {v : Fin 29 → M.Domain}
    (q : Co_prepared_q_d CM ω Ω A z X p₀ s x v) : (∀ i, M.mem (v i) q.D) ∧ Co_c1_cert0_d kp v := by
  obtain_dep ⟨s,u,_,coords,_,cert⟩ := q.history
  let E := smdl_structure_l I (R := q.R) q.src.1.2.1
  let ρ : Env E 29 := ⟨u,fun _ => s⟩
  let t : Fin 29 → Term 29 := .bound
  have ex := (co_c1_cert0_sat_l kp (image_env_l (M := E) (N := M) Subtype.val ρ) t).mp
    ((smem_delta_image_l I q.src q.transitive (co_c1_cert0_delta_l t) ρ).mp
      ((co_c1_cert0_sat_l q.kpD ρ t).mpr cert))
  exact ⟨fun i => coords i ▸ (u i).property,(funext coords) ▸ ex⟩

/-- 原档案携带末行及指定末箭头，原三元组在 T 中遗传可数。 -/
theorem Co_prepared_q_d.lt_at_l {ω Ω A z X p₀ s x p : M.Domain} {v : Fin 29 → M.Domain}
    (q : Co_prepared_q_d CM ω Ω A z X p₀ s x v) (P : Co_pmax_condition_d Z ω Ω z p₀)
    (code : Rt_tuple_d (fun i : Fin 3 => [q.D,q.J.val,q.a.val].get i) p)
    (hz : v 8 = z) (hc : v 25 = P.c) (hk : v 9 = P.k.val) (hJ : v 10 = P.J.val) (ha : v 26 = P.a.val) :
    Kh_counted_in_d q.D ω p₀ ∧ Co_strength_at_d Z P (q.condition_l CM code) (v 23) := by
  obtain_dep ⟨inside,ambient⟩ := q.archive_read_l CM
  obtain_dep ⟨succ,root,last,model,_,_,jJ,_,_⟩ := ambient.2
  obtain_dep ⟨tr,src⟩ := (co_member0_iff_l kp).mp model
  exact_pack ⟨q.original,v 4,v 5,v 6,v 7,v 11,v 18,v 20,v 21,v 22,v 24,
    succ,q.diagram,q.linear,hz ▸ hc ▸ root,hk ▸ hJ ▸ q.successors,q.limits,last,tr,src,
    q.height_eq ▸ q.last,q.arrow,inside 21,ha ▸ q.parameter_image,hJ ▸ jJ,q.trace⟩

theorem Co_prepared_q_d.lt_l {ω Ω A z X p₀ s x p : M.Domain} {v : Fin 29 → M.Domain}
    (q : Co_prepared_q_d CM ω Ω A z X p₀ s x v) (P : Co_pmax_condition_d Z ω Ω z p₀)
    (code : Rt_tuple_d (fun i : Fin 3 => [q.D,q.J.val,q.a.val].get i) p)
    (hz : v 8 = z) (hc : v 25 = P.c) (hk : v 9 = P.k.val) (hJ : v 10 = P.J.val) (ha : v 26 = P.a.val) :
    Co_pmax_lt_d Z P (q.condition_l CM code) :=
  let h := q.lt_at_l CM P code hz hc hk hJ ha
  ⟨h.1,(co_strength_at_iff_l Z P _).mpr ⟨v 23,h.2⟩⟩

/-- 后一次真实加强运输准备得到的完整档案，给出对原条件的严格加强。 -/
theorem Co_prepared_q_d.lt_trans_l {ω Ω A z X p₀ s x p₁ p₂ : M.Domain} {v : Fin 29 → M.Domain}
    (q : Co_prepared_q_d CM ω Ω A z X p₀ s x v) (P : Co_pmax_condition_d Z ω Ω z p₀)
    (Q : Co_pmax_condition_d Z ω Ω z p₂) (hw : M.IsOmega ω)
    (code : Rt_tuple_d (fun i : Fin 3 => [q.D,q.J.val,q.a.val].get i) p₁)
    (hz : v 8 = z) (hc : v 25 = P.c) (hk : v 9 = P.k.val) (hJ : v 10 = P.J.val) (ha : v 26 = P.a.val)
    (upper : Co_pmax_lt_d Z (q.condition_l CM code) Q) : Co_pmax_lt_d Z P Q := by
  obtain_dep ⟨α,T,B,G,H,i,d,Y,S,j,J',_,diag,_,root,_,_,last,trY,dst,edge,_,yQ,jb,jJ,trace⟩ := upper.2
  have e := diag.elementary z i j q.c q.D q.R d Y S edge root last q.src.1 dst.1
  obtain_dep ⟨inside,cert⟩ := q.archive_read_l CM
  have orig : Smem_d I (v 25) P.D P.R := hc.symm ▸ P.src
  obtain_dep ⟨tr,pins,p₀,count⟩ := q.support
  obtain_dep ⟨prod,ops,codes⟩ := q.program
  have moved := co_checked_strength_move_l Z hw q.transitive trY q.src dst e (Q.transitive _ yQ)
    inside cert q.archive_omega orig.1 P.kpD prod ops codes tr pins p₀ count jJ
    (q.parameter_eq ▸ jb) q.trace trace
  rw [hz,hc,hk,hJ,ha] at moved
  obtain_dep ⟨small,j,_,edge⟩ := moved
  exact ⟨small,(co_strength_at_iff_l Z P Q).mpr ⟨j,edge⟩⟩

set_option maxHeartbeats 80000 in
/-- C2 与 C3 使用共同坍塌已经选出的准备滤子。
    小壳的强极限假设仅用于现有弱名称求值所需的全幂集模式。 -/
theorem co_family_prepared_l {ω Ω χ C a θ K b W P Q F B μ η X R c κ J r z P₀ R₀ U₀ A Tpos Tneg x σ : M.Domain}
    (h : Co_family_history_d CM ω Ω χ C a θ K b W P Q F B μ η X R c κ J r z)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I Ω ω) (hη : Woodin_d I η)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (strongχ : M.IsStrongLimitCardinal I χ)
    (hC : H_d I χ C) (dst₀ : Smem_d I a C R₀)
    (hK : H_d I θ K) (dst₁ : Smem_d I b K U₀) (strongθ : M.IsStrongLimitCardinal I θ)
    (cf : M.IsCofinality I σ θ) (ησ : M.mem η σ) (Ωσ : M.mem Ω σ)
    (zero : ∀ y, ¬ M.mem y z) (orig : Co_row_d Z ω c X R κ J P₀) (wX : M.mem ω X)
    (rX : M.mem r X) (xX : M.mem x X)
    (param : Co_parameter_witness_d orig.kp ⟨ω,wX⟩ ⟨κ,orig.kappa_mem⟩ ⟨r,rX⟩ ⟨x,xX⟩)
    (ba : Baire_d I ω B) (words : Fseq_space_d I ω Q F)
    (posW : M.mem Tpos W) (negW : M.mem Tneg W)
    (base : ∀ y, M.mem y A ↔ Tp_projection_d I ω ω Q F Tpos y)
    (compl : ∀ y, Fn0_d ω ω y → (Tp_projection_d I ω ω Q F Tpos y ↔ ¬ Tp_projection_d I ω ω Q F Tneg y))
    (templates : ∀ n (φ : Rt_form_m n), ∃ T U, M.mem T W ∧ M.mem U W ∧
      (∀ y, Fn0_d ω ω y → (Tp_projection_d I ω ω Q F T y ↔ ¬ Tp_projection_d I ω ω Q F U y)) ∧
      Kq_template_d I ω A B Q F T φ) :
    ∃ q : Co_prepared_q_d CM ω Ω A z X h.original h.archive x h.v, M.MemberSubset h.shells.D q.D ∧
      (∀ y, M.mem y h.shells.D → (M.mem y q.J.val ↔ M.mem y (h.v 19))) := by
  let s := h.shells
  have dc := ZFC.dc_l I CM hw
  obtain_dep ⟨id,idf⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal kp)).mpr ⟨id,idf.1⟩
  obtain_dep ⟨_,cof⟩ := cf.hasCofinalSequence
  have lim := cof.isLimitOrdinal
  have wσ := cf.isCardinal.1.transitive Ω Ωσ ω wΩ
  have wθ := (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ wσ)
    (fun lt => lim.1.transitive σ lt ω wσ)
  have wg₀ := mh_collapse_weak_ground_l CM hw reg.isLimitOrdinal wχ strongχ hC dst₀ s.src₀ s.trD s.map₀
  have wg₁ := mh_collapse_weak_ground_l CM hw lim wθ strongθ hK dst₁ s.src₁ s.trN s.map₁
  have cMap := (s.inv₁ C s.D).mpr s.cut_entry
  have data := co_preparation_history_l CM
    (H := K) (C := C) (K := s.D) (N := s.N) (f := s.l) (j := s.j)
    (Q := h.q) (T := h.t) (p := h.p) (q := h.archive) (P := h.pow) (J := h.ns)
    (Q' := h.q') (T' := h.t') (U := h.filter) (v := h.v)
    hw reg wχ hC dst₀ dst₁ (ZF.h_transitive_l I Z hK)
    s.src₀ s.src₁ s.trD s.trN s.map₁ cMap s.map₀ wf s.kpD s.kpN wg₀.sep wg₀.power wg₁.sep wg₁.power
    (s.map₀.1.1.input_mem_of_pairMember h.q_image) (s.map₀.1.1.input_mem_of_pairMember h.t_image)
    h.order h.seed_mem h.accepted h.generic_small h.generic_big h.q_image h.t_image h.ground_order h.cut_order
    (h.omega.symm ▸ s.omega₀) h.height_image h.ns_image hΩ h.power_mem h.power h.ground_ns
    h.archive_mem h.inside h.record h.cert
  obtain_dep ⟨e,k,eval⟩ := data.2.2
  obtain_dep ⟨_,D₀,slice⟩ := eval.2.2.2.2.2.2.2.2.2
  obtain_dep ⟨N,cN,RN,cD,RD,l,gN,gD,_,hd,
    trN,trD,incl,dN,_,_,_,_,_,_,fix,keep,count,oldHC,readback⟩ := slice.2.2.2.2
  obtain_dep ⟨omega,wN,shared,cover,large,ma,omegaParam,_,_,J',_,_,ns,_,_,_,trace,oldTrace,prec,lift⟩ :=
    readback.2.2.2.2.2.2.2
  let E := smdl_structure_l I (R := RD) gD.1.2.1
  let f y : E.Domain := ⟨l (k y),hd y⟩
  let w := f (e ⟨h.v 1,h.inside 1⟩)
  let v := f (e ⟨h.v 18,h.inside 18⟩)
  let p := f (e ⟨h.v 27,h.inside 27⟩)
  let J₁ := f J'
  have qsize : M.CardinalLessOrEqual I h.q' η := h.size_order.elim fun a sa => ⟨a,sa.1⟩
  obtain_dep ⟨_,_,_,_,_,_,_,lg,rk,⟨sm,regularTheory⟩,_,⟨C',cD',real⟩,project,hpowers⟩ :=
    large hK strongθ cf ησ Ωσ qsize h.q_image_big h.t_image_big h.height_image_big
  let ke : E.Models KP := ⟨sm.1,fun σ hs => sm.2 _ (.kp_axiom σ hs)⟩
  have ⟨_,eqk,eqJ,eqc,eqr⟩ := h.init
  have src : Smem_d I (h.v 25) X R := eqc.symm ▸ orig.model
  have ep : Smap_d I ω (h.v 25) (h.v 20) X (h.v 21) (h.v 23) :=
    eqc.symm ▸ h.last_elementary
  let L := smdl_structure_l I (R := R) orig.model.1.2.1
  let a : L.Domain := ⟨h.v 9,eqk.symm ▸ orig.kappa_mem⟩
  let b : L.Domain := ⟨h.v 26,eqr.symm ▸ rX⟩
  have ea : a = (⟨κ,orig.kappa_mem⟩ : L.Domain) := Subtype.ext eqk
  have eb : b = (⟨r,rX⟩ : L.Domain) := Subtype.ext eqr
  have oldp : Co_parameter_witness_d orig.kp ⟨ω,wX⟩ a b ⟨x,xX⟩ := by
    rw [ea,eb]
    exact param
  have param' := (omegaParam ke).2 src orig.kp ep orig.transitive wX xX
    (eqk.symm ▸ orig.kappa_mem) (eqr.symm ▸ rX) oldp
  have closed := cover hK lim wθ h.q_image_big h.t_image_big h.height_image_big
  have w_eq : w.val = ω := (fix ⟨h.v 1,h.inside 1⟩).trans h.omega
  have v_eq : v.val = h.v 18 := fix ⟨h.v 18,h.inside 18⟩
  have p_eq : p.val = h.v 27 := fix ⟨h.v 27,h.inside 27⟩
  have ma₁ : Formula.satisfies (⟨Fin.cases w (fun _ => v),fun _ => w⟩ : Env E 2) co_prepared_ma_m :=
    (Formula.closed_env_l _ co_prepared_ma_closed_l (funext (Fin.cases rfl (fun _ => rfl)))).mp (ma h.concrete).2
  obtain_dep ⟨_,_,pr,_,_,_,ideal,points,normal⟩ := prec hη h.concrete h.budget
  have infΩ : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I Z hw,id,idf.1⟩
  have regΩ := ZFC.hartogs_regular_l I CM hw infΩ hΩ
  have kLim : M.IsLimitOrdinal v.val := v_eq.symm ▸
    (s.map₀.limit_l Z hw s.trD (ZF.h_transitive_l I Z hC) s.src₀ dst₀ h.height_image).mpr regΩ.isLimitOrdinal
  let ρv : Env E 1 := ⟨fun _ => v,fun _ => v⟩
  have kLim' := (KP.limit0_sat_l ke ρv .newest).mp
    ((smem_delta_image_l I gD trD (KP.limit0_delta_l .newest) ρv).mpr
      ((KP.limit0_sat_l kp (image_env_l (M := E) (N := M) Subtype.val ρv) .newest).mpr kLim))
  have bd := ns_bounded_l ke kLim' ns
  have mbd : Id_bounded_d v.val J₁.val := fun i hi =>
    let y : E.Domain := ⟨i,trD _ v.property _ hi⟩
    (smem_member_l I gD.1 gD.2 y J₁).mp (bd y ((smem_member_l I gD.1 gD.2 y v).mpr hi))
  obtain_dep ⟨V,Vpow,_,_⟩ := hpowers
  let ρ : Env _ 2 := ⟨Fin.cases V (fun _ => e ⟨h.v 18,h.inside 18⟩),fun _ => V⟩
  have powD := (Formula.satisfies_isPowerSet_iff (image_env_l f ρ) (.bound 0) (.bound 1)).mp
    ((readback.2.1 _ ρ).mp ((Formula.satisfies_isPowerSet_iff ρ (.bound 0) (.bound 1)).mpr Vpow))
  have common := eval.2.2.2.2.2.2.2.1
  obtain_dep ⟨P₂,pow₂,_⟩ := common V
  let τ : Env _ 2 := ⟨Fin.cases P₂ (fun _ => V),fun _ => P₂⟩
  have double := (Formula.satisfies_isPowerSet_iff (image_env_l f τ) (.bound 0) (.bound 1)).mp
    ((readback.2.1 _ τ).mp ((Formula.satisfies_isPowerSet_iff τ (.bound 0) (.bound 1)).mpr pow₂))
  have circle := co_regular_circle_l ke kLim'.1 sm ⟨f V,f P₂,powD,double⟩ regularTheory
  have powsource : FilterZF.Source_d (l D₀) v.val (f V).val := by
    intro a
    constructor
    · intro aV
      have ha := trD _ (f V).property _ aV
      let y : E.Domain := ⟨a,ha⟩
      exact ⟨ha,(image_subset_iff_l Subtype.val (fun _ _ h => Subtype.ext h) (smem_full_l I gD trD)).mpr
        ((powD y).mp ((smem_member_l I gD.1 gD.2 y (f V)).mpr aV))⟩
    · rintro ⟨ha,sub⟩
      let y : E.Domain := ⟨a,ha⟩
      exact (smem_member_l I gD.1 gD.2 y (f V)).mp ((powD y).mpr
        ((image_subset_iff_l Subtype.val (fun _ _ h => Subtype.ext h) (smem_full_l I gD trD)).mp sub))
  have theory := il_cut_theory_l Z wf hw gD trD sm
  have row : Co_row_d Z ω cD (l D₀) RD v.val J₁.val (f V).val :=
    ⟨trD,gD,v.property,J₁.property,(f V).property,ke,kLim,mbd,theory.2.1,
      theory.2.2 _ v.property kLim.1,powsource,ideal,normal⟩
  obtain_dep ⟨iter,run⟩ := lift hK strongθ cf ησ Ωσ qsize h.q_image_big h.t_image_big h.height_image_big
    hη h.concrete h.budget h.tall z zero
  obtain_dep ⟨Tp,tp,tt⟩ := s.tree_function.2.2 Tpos posW
  have collapse T T' (tt : Rd_entry_d T T' s.J) :=
    let hT := s.projections T T' tt
    And.intro hT.2.1 hT.2.2.1
  obtain ⟨trp,p₁⟩ := collapse _ _ tt
  have qN := s.map₁.1.1.input_mem_of_pairMember ((s.inv₁ Q s.Q').mpr s.alphabet_entry)
  obtain_dep ⟨A₀,aD,read⟩ := project s.Q' Tp s.F' (incl _ qN) (incl _ tp) s.words trp
  have exactA y := (read y).1.trans ((and_congr_right fun _ => (p₁ y).trans (base y).symm).trans and_comm)
  obtain_dep ⟨P',pN,_,pair⟩ := s.alphabet
  let aD₀ : E.Domain := ⟨h.archive,keep _ h.archive_mem⟩
  let wD : Fin 29 → E.Domain := fun i => ⟨h.v i,keep _ (h.inside i)⟩
  let ρ : Env E 30 := ⟨Fin.cases aD₀ wD,fun _ => aD₀⟩
  let t : Fin 29 → Term 30 := fun i => .bound i.succ
  let ρ₀ := image_env_l (M := E) (N := M) Subtype.val ρ
  have pack := (rt_tuple0_sat_l ke.1 ρ t .newest).mp
    ((smem_delta_image_l I gD trD (rt_tuple0_delta_l t .newest) ρ).mpr
      ((rt_tuple0_sat_l Z.1 ρ₀ t .newest).mpr h.record))
  have cert := (co_c1_cert0_sat_l ke ρ t).mp
    ((smem_delta_image_l I gD trD (co_c1_cert0_delta_l t) ρ).mpr
      ((co_c1_cert0_sat_l kp ρ₀ t).mpr h.cert))
  obtain_dep ⟨_,_,_,_,_,crit,_,par,_⟩ := h.cert.2
  have p₀_code : Rt_tuple_d (fun i : Fin 3 => [X,h.v 10,h.v 26].get i) h.original := by
    rw [eqJ,eqr]
    exact h.original_code
  refine ⟨{
    D := l D₀, c := cD, R := RD, src := gD, transitive := trD, count := count s.count,
    theory := sm, kpD := ke, w := w, k := v, a := p, J := J₁, omega_eq := w_eq, height_eq := v_eq,
    parameter_eq := p_eq, omega := omega, height := (omegaParam ke).1, circle := circle, ma := ma₁, ns := ns,
    ideal := ideal, nonprincipal := points, normal := normal, precipitous := pr,
    row := ⟨_,row⟩, iterable := iter,
    parameter := param', code := rt_tuple_exists_l kp _, original_code := p₀_code,
    original := oldHC _ h.original_in h.original_tr h.original_count,
    history := ⟨aD₀,wD,rfl,fun _ => rfl,pack,cert⟩,
    archive_omega := h.omega,
    support := ⟨h.original_tr,h.support,h.original_in,h.original_count.elim fun a ha => ⟨a,keep _ ha.1,ha.2⟩⟩,
    program := h.program,
    diagram := h.diagram, linear := h.linear, successors := eqk.symm ▸ eqJ.symm ▸ h.steps,
    limits := h.limits,
    arrow := keep _ (h.inside 23), last := v_eq.symm ▸ h.last_map,
    elementary := ep, critical_image := v_eq.symm ▸ crit,
    parameter_image := p_eq.symm ▸ par, trace := trace, A₀ := A₀, A_mem := aD, A_trace := exactA,
    stages := ?_ },keep,oldTrace⟩
  intro α T Q₁ G H i bound diag lin zd steps limits iα
  obtain_dep ⟨Q₂,G₂,U₁,F₁,history,well⟩ := run α T Q₁ G H bound diag lin zd steps limits
  obtain_dep ⟨c',Y,E,iY,row⟩ := history.1.model_l Z iα
  obtain_dep ⟨B₀,B₁,N',D',a',R',d',S',j',k',_,bD',trace₀,trace₁,_,trD',_,_,dst,_,map,_,leg,bk,_,truth⟩ :=
    kc_prepared_iteration_stage_l Z hw wf dc hΩ wΩ ba diag lin zero zd gD trD gN trN dN history iY row
      (well i c' Y E iY row) lg rk wN (incl _ h.L_mem) (incl _ h.J₀_mem) cD' h.table_prod h.table_fn h.table
      real closed shared project incl qN s.alphabet_entry pN pair s.inv₁ words s.words s.tree_restriction
      s.tree_function posW negW base compl templates collapse (s.ranks strongθ.1)
  have eq := Z.1.eq_of_same_members B₀ A₀ fun x => (trace₀ x).trans (exactA x).symm
  exact_pack ⟨D',d',S',k',B₁,trD',dst,map,leg,bD',eq ▸ bk,trace₁,truth⟩

end YesMetaZFC.SetTheory.Pmax
