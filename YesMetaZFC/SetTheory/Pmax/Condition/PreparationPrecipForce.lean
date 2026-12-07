import YesMetaZFC.SetTheory.Ideal.Precipitous
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.SetTheory.Pmax.Condition.HereditaryNS
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPrecipitous
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationMAForce
import YesMetaZFC.Model.Forcing.Ground.SmallPower
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Ideal.MemberFull

section _merged_0_PreparationHereditaryPrecipitous
/-! # 遗传片段中的理想分割列与非空交分支 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 直接使用 Jech–Prikry 分割列下传 precipitousness。分割的极大性只须检查载体的子集，
    背景给出的分支则由这条分割列自身的传递闭包界住。 -/
theorem co_hchi_precipitous_l {χ H : M.Domain} (lim : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (nh : Nonempty {x // M.mem x H}) (w D J : (rt_model_l H nh).Domain)
    (hw : M.IsOmega w.val) (wχ : M.mem w.val χ) (prec : Id_precipitous_d w.val D.val J.val) :
    Id_precipitous_d w D J := by
  let L := rt_model_l H nh
  have tr := ZF.h_transitive_l I Z hH
  have ext := rt_model_ext_l Z.1 tr nh
  let lift (A : L.Domain) (x : M.Domain) (h : M.mem x A.val) : L.Domain := ⟨x,tr A.val A.property x h⟩
  have sub (A B : L.Domain) : L.MemberSubset A B ↔ M.MemberSubset A.val B.val :=
    ⟨fun h x hx => h (lift A x hx) hx,fun h x hx => h x.val hx⟩
  have pos (A : L.Domain) : Id_pos_d D J A ↔ Id_pos_d D.val J.val A.val := and_congr (sub A D) Iff.rfl
  have localize {A : M.Domain} (h : Id_pos_d D.val J.val A) : M.mem A H :=
    ZF.h_subsets_l I Z lim hH D.property A h.1
  have pair (p x y : L.Domain) : KPair_d L p x y ↔ KPair_d M p.val x.val y.val := by
    let ρ : Env L 3 := ⟨Fin.cases p (Fin.cases x (fun _ => y)),fun _ => p⟩
    exact (kpair_sat_l L ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      (rt_kpair_formula_l tr nh Z.1 ρ (.bound 0) (.bound 1) (.bound 2))
  have entry (x y F : L.Domain) := rt_entry_l tr nh Z.1 x y F
  have part (S W : L.Domain) (p : Id_part_d D J S W) : Id_part_d D.val J.val S.val W.val := by
    refine ⟨(pos S).mp p.1,?_,?_,?_⟩
    · intro a ha
      let a₀ := lift W a ha
      exact ⟨(pos a₀).mp (p.2.1 a₀ ha).1,(sub a₀ S).mp (p.2.1 a₀ ha).2⟩
    · rintro a ha b hb ⟨c,hc,ca,cb⟩
      let a₀ := lift W a ha
      let b₀ := lift W b hb
      let c₀ : L.Domain := ⟨c,localize hc⟩
      exact congrArg Subtype.val (p.2.2.1 a₀ ha b₀ hb
        ⟨c₀,(pos c₀).mpr hc,(sub c₀ a₀).mpr ca,(sub c₀ b₀).mpr cb⟩)
    · intro b hb bs
      let b₀ : L.Domain := ⟨b,localize hb⟩
      obtain_dep ⟨a,c,ha,hc,ca,cb⟩ := p.2.2.2 b₀ ((pos b₀).mpr hb) ((sub b₀ S).mpr bs)
      exact_pack ⟨a.val,c.val,ha,(pos c).mp hc,(sub c a).mp ca,(sub c b₀).mp cb⟩
  intro S F seq
  have seqM : Id_part_seq_d w.val D.val J.val S.val F.val := by
    refine_pack ⟨(pos S).mp seq.1,?_,?_,?_,?_,?_⟩
    · intro p hp
      obtain_dep ⟨n,W,hn,hpW⟩ := seq.2.1 (lift F p hp) hp
      exact ⟨n.val,W.val,hn,(pair ..).mp hpW⟩
    · intro n hn
      obtain_dep ⟨W,nW⟩ := seq.2.2.1 (lift w n hn) hn
      exact ⟨W.val,(entry ..).mp nW⟩
    · intro n A B nA nB
      have nAh := rd_entry_transitive_l tr F.property nA
      have nBh := rd_entry_transitive_l tr F.property nB
      exact congrArg Subtype.val (seq.2.2.2.1 ⟨n,nAh.1⟩ ⟨A,nAh.2⟩ ⟨B,nBh.2⟩
        ((entry ..).mpr nA) ((entry ..).mpr nB))
    · intro n W hn nW
      have h := rd_entry_transitive_l tr F.property nW
      exact part S ⟨W,h.2⟩ (seq.2.2.2.2.1 (lift w n hn) ⟨W,h.2⟩ hn ((entry ..).mpr nW))
    · intro n m A B b hn hm nA mB hb
      have nAh := rd_entry_transitive_l tr F.property nA
      have mBh := rd_entry_transitive_l tr F.property mB
      let n₀ := lift w n hn
      let m₀ : L.Domain := ⟨m,mBh.1⟩
      let A₀ : L.Domain := ⟨A,nAh.2⟩
      let B₀ : L.Domain := ⟨B,mBh.2⟩
      let b₀ := lift B₀ b hb
      obtain_dep ⟨a,ha,ba⟩ := seq.2.2.2.2.2 n₀ m₀ A₀ B₀ b₀ hn ((rt_successor_l tr nh Z.1 m₀ n₀).mpr hm)
        ((entry ..).mpr nA) ((entry ..).mpr mB) hb
      exact ⟨a.val,ha,(sub b₀ a).mp ba⟩
  obtain_dep ⟨B,branch⟩ := prec S.val F.val seqM
  obtain_dep ⟨T,μ,t,μχ,size⟩ := (hH F.val).mp F.property
  have coord {n A} (hn : M.mem n w.val) (nA : Rd_entry_d n A B) : M.mem n T ∧ M.mem A T := by
    obtain_dep ⟨W,nW⟩ := seqM.2.2.1 n hn
    have h := rd_entry_transitive_l t.1 t.2.1 nW
    exact ⟨h.1,t.1 W h.2 A (branch.2.2.2.1 n W A hn nW nA)⟩
  have th := (hH T).mpr (ZF.hmem_of_subset_l I Z lim t.1 (fun _ h => h) μχ size)
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I T T
  have pH := ZF.h_product_limit_l Z hw lim wχ hH th th prod
  have bH := ZF.h_subsets_l I Z lim hH pH B (fun p hp => by
    obtain_dep ⟨n,A,hn,h⟩ := branch.1 p hp
    have c := coord hn ⟨p,h,hp⟩
    exact (prod p).mpr ⟨n,c.1,A,c.2,h⟩)
  let B₀ : L.Domain := ⟨B,bH⟩
  refine_pack ⟨B₀,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain_dep ⟨n,A,hn,h⟩ := branch.1 p.val hp
    have mn := h.mem_l M tr p.property
    exact ⟨⟨n,mn.1⟩,⟨A,mn.2⟩,hn,(pair ..).mpr h⟩
  · intro n hn
    obtain_dep ⟨A,nA⟩ := branch.2.1 n.val hn
    exact ⟨⟨A,(rd_entry_transitive_l tr bH nA).2⟩,(entry ..).mpr nA⟩
  · intro n A C nA nC
    exact Subtype.ext (branch.2.2.1 n.val A.val C.val ((entry ..).mp nA) ((entry ..).mp nC))
  · intro n W A hn nW nA
    exact branch.2.2.2.1 n.val W.val A.val hn ((entry ..).mp nW) ((entry ..).mp nA)
  · intro n m A C hn hm nA mC
    exact (sub C A).mpr (branch.2.2.2.2.1 n.val m.val A.val C.val hn ((rt_successor_l tr nh Z.1 m n).mp hm)
      ((entry ..).mp nA) ((entry ..).mp mC))
  · obtain_dep ⟨x,hx⟩ := branch.2.2.2.2.2
    obtain_dep ⟨n,_,hn⟩ := hw.1.1
    obtain_dep ⟨A,nA⟩ := branch.2.1 n hn
    have aH := (rd_entry_transitive_l tr bH nA).2
    exact ⟨⟨x,tr A aH x (hx n A hn nA)⟩,fun m C hm mC => hx m.val C.val hm ((entry ..).mp mC)⟩

/-- 真实 NS 与 precipitousness 在同一个遗传片段中同时成立。幂集参数只用于收入 NS 本身。 -/
theorem co_hchi_ns_precipitous_l {χ H ω κ J P : M.Domain} (lim : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (hw : M.IsOmega ω) (wχ : M.mem ω χ) (κH : M.mem κ H)
    (power : M.IsPowerSetOf P κ) (pH : M.mem P H) (ns : Ns_ideal_d κ J)
    (prec : Id_precipitous_d ω κ J) :
    ∃ wH : M.mem ω H, ∃ jH : M.mem J H,
      let nh : Nonempty {x // M.mem x H} := ⟨⟨κ,κH⟩⟩
      let L := rt_model_l H nh
      Ns_ideal_d (M := L) ⟨κ,κH⟩ ⟨J,jH⟩ ∧ Id_precipitous_d (M := L) ⟨ω,wH⟩ ⟨κ,κH⟩ ⟨J,jH⟩ := by
  have wH := ZF.h_ordinal_l I Z lim hH wχ
  have jH := ZF.h_subsets_l I Z lim hH pH J (fun A AJ => (power A).mpr ((ns A).mp AJ).1)
  exact ⟨wH,jH,co_native_ns_l (ZF.h_transitive_l I Z hH) κH jH (ZF.h_subsets_l I Z lim hH κH) ns,
    co_hchi_precipitous_l Z lim hH ⟨⟨κ,κH⟩⟩ ⟨ω,wH⟩ ⟨κ,κH⟩ ⟨J,jH⟩ hw wχ prec⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationHereditaryPrecipitous

section _merged_1_PreparationPrecipForce
/-! # 原遗传片段中的真实非平稳理想与 precipitous 力迫句 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 仅以两个检查坐标表达原片段中真实 NS 的正规性和 precipitous 性。 -/
set_predicate Co_prepared_precip_d / co_prepared_precip_formula_m (ω κ) in M using (Extensional M) :=
  ⟪∃ J, Ns_ideal_d(κ,J) ∧ Id_ideal_d(κ,J) ∧ Id_nonprincipal_d(κ,J) ∧
    id_normal_sat_l(κ,J) ∧ id_precipitous_sat_l(ω,κ,J)⟫

noncomputable abbrev co_prepared_precip_m : Formula 1 2 := co_prepared_precip_formula_m (.bound 0) (.bound 1)

theorem co_prepared_precip_closed_l : co_prepared_precip_m.FreeClosed :=
  co_prepared_precip_formula_m_freeClosed _ _ rfl rfl

variable (I₀ : kpair_convention_l.Interpretation M) in
/-- 一份地面幂集即可界住扩张中旧 κ 上的全部子集。 -/
set_predicate Co_precip_power_budget_d / co_precip_power_budget_m (κ χ Q) in M using I₀, (Extensional M) :=
  ⟪∃ D P μ, Formula.satisfies_isCartesianProduct_iff(D,κ,Q) ∧
    Formula.satisfies_isPowerSet_iff(P,D) ∧ μ ∈ χ ∧ Formula.satisfies_cardinalLessOrEqual_iff(P,μ)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 准备偏序至多 η 大小，所以只需一个低于 χ 的地面 (2^eta) 上界。 -/
theorem co_precip_power_budget_l {ω κ η χ Q P μ : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω η) (kη : M.MemberSubset κ η)
    (size : M.CardinalLessOrEqual I Q η) (power : M.IsPowerSetOf P η) (μχ : M.mem μ χ)
    (pμ : M.CardinalLessOrEqual I P μ) :
    Co_precip_power_budget_d I κ χ Q := by
  obtain_dep ⟨D,d⟩ := ZF.exists_cartesianProduct Z I κ Q
  obtain ⟨P₀,p₀⟩ := ZF.exists_powerSet Z D
  obtain_dep ⟨f,ff⟩ := ZF.infinite_product_l I Z hw inf (ZF.exists_inclusionInjection Z I kη) size d
  obtain_dep ⟨g,gg⟩ := ZF.power_injection_l I Z p₀ power ff
  obtain_dep ⟨h,hh⟩ := pμ
  exact_pack ⟨D,P₀,μ,d,p₀,μχ,ZF.exists_compositionInjection Z I gg hh⟩

/-- 在给定正则遗传切片中选取 §8.2 共用的实际准备和地面理想。
    一个幂集大小界同时给出偏序的成员资格、地面幂集和迫后幂集预算。 -/
theorem co_woodin_ma_hchi_data_l {ω κ η χ H Pη : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (wd : Woodin_d I η) (reg : M.IsRegularCardinal I χ)
    (layer : H_d I χ H) (power : M.IsPowerSetOf Pη η) (small : M.CardinalLess I Pη χ) :
    M.mem ω χ ∧ M.mem κ χ ∧
    ∃ Q R b P J, Cond_order_d M Q R Q ∧ Top_d Q R b ∧ M.Equinumerous I Q η ∧
      M.mem Q H ∧ M.mem R H ∧ Co_cut_order_d I ω Q R Q ∧ Co_levy_ma_order_d I ω κ η Q R ∧
      M.IsPowerSetOf P κ ∧ M.mem P H ∧ Ns_ideal_d κ J ∧ M.mem J H ∧ Co_precip_power_budget_d I κ χ Q := by
  obtain_dep ⟨wη,rη,_,_,_,κη⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  have oη := rη.isCardinal.1
  obtain_dep ⟨μ,μχ,pμ⟩ := ZF.ordinal_small_bound_l I Z reg.isCardinal.1 small
  obtain_dep ⟨f,ff⟩ := ZF.exists_singletonInjectionToPowerSet Z I power
  obtain_dep ⟨g,gg⟩ := pμ
  have ημ := ZF.exists_compositionInjection Z I ff gg
  have ηχ : M.mem η χ := by
    rcases (reg.isCardinal.1.mem μχ).trichotomy Z.1 oη (KP.difference_exists_d (ZF.modelsKP Z))
      (KP.intersection_exists_d (ZF.modelsKP Z) μ η) with eq | lt | gt
    · exact (Z.1.eq_of_same_members μ η eq) ▸ μχ
    · exact (rη.isCardinal.2 μ lt (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_inclusionInjection Z I (oη.transitive μ lt)) ημ)).elim
    · exact reg.isCardinal.1.transitive μ μχ η gt
  have κχ := reg.isCardinal.1.transitive η ηχ κ κη
  obtain_dep ⟨Q,R,b,O,top,size,cut,data,hmem,_⟩ := co_woodin_ma_preparation_l CM hw hκ wd
  have ⟨qH,rH⟩ := hmem χ H reg ηχ layer
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet Z κ
  obtain_dep ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (oη.transitive κ κη)
  obtain_dep ⟨j,jj⟩ := ZF.power_injection_l I Z hP power ii
  have pH := (layer P).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal
    (fun x hx y hy => (hP y).mpr (hκ.1.transitive y ((hP x).mp hx y hy))) (fun _ h => h)
    μχ (ZF.exists_compositionInjection Z I jj gg))
  obtain_dep ⟨J,nJ⟩ := ns_ideal_exists_l Z κ
  have jH := ZF.h_subsets_l I Z reg.isLimitOrdinal layer pH J (fun A hA => (hP A).mpr ((nJ A).mp hA).1)
  have budget := co_precip_power_budget_l CM hw
    ⟨rη.isCardinal,ZF.exists_inclusionInjection Z I (oη.transitive ω wη)⟩ (oη.transitive κ κη)
    (size.elim fun h hh => ⟨h,hh.1⟩) power μχ ⟨g,gg⟩
  exact_pack ⟨reg.isCardinal.1.transitive η ηχ ω wη,κχ,Q,R,b,P,J,O,top,size,qH,rH,cut,data,hP,pH,nJ,jH,budget⟩

/-- 实际扩张中，原 κ 的整个幂集属于同一个遗传片段。
    只使用地面预算与扩张中该片段的极限指标。 -/
theorem co_precip_power_value_l {κ χ Q R b : M.Domain}
    {G : M.Domain → Prop} (O : Cond_order_d M Q R Q) (g : Generic_d M Q R Q G) (bg : G b)
    (e : M.Domain → (extension_l M Z Q R Q G).Domain) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z Q R Q G).mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)
    (ev : ∀ a s, Check_d M b a s → Qval_d M Q R Q G s (e a))
    (ord : M.IsOrdinal κ) (budget : Co_precip_power_budget_d I κ χ Q) :
    let E := extension_l M Z Q R Q G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    ∀ H : E.Domain, E.IsLimitOrdinal (e χ) → H_d J (e χ) H →
      ∃ P : E.Domain, E.IsPowerSetOf P (e κ) ∧ E.mem P H := by
  intro E J H lim layer
  let ZE := preserves_zf_l O Z g
  obtain_dep ⟨D,P,μ,d,p,μχ,f,ff⟩ := budget
  obtain_dep ⟨P',pow,h,hh⟩ := sm_power_bound_l CM O g bg ei ef ev d p
  have size := ZF.exists_compositionInjection ZE J hh (image_injection_l e ei ef ff)
  have k := image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z g) ord
  have tr : E.TransitiveSet P' := fun x hx y hy =>
    (pow y).mpr (k.transitive y ((pow x).mp hx y hy))
  exact ⟨P',pow,(layer P').mpr (ZF.hmem_of_subset_l J ZE lim tr (fun _ h => h)
    ((image_member_l e ei ef).mpr μχ) size)⟩

section
variable (I₀ : kpair_convention_l.Interpretation M)

private set_predicate Co_precip_cut_extra_d / co_precip_cut_extra_m (κ η χ Q) in M using I₀, (Extensional M) :=
  ⟪Formula.satisfies_isOrdinal_iff(κ) ∧ woodin_sat_l(η) ∧ Co_precip_power_budget_d(κ,χ,Q)⟫

end

/-- 在原 (H_chi) 中，具体 Woodin 准备的每个正条件都给出真实 NS 的
    precipitous 力迫证书。句子只使用在片段内实际构造的检查名称。 -/
theorem co_preparation_precip_force_l {η χ H c S : M.Domain}
    (reg : M.IsRegularCardinal I χ) (hH : H_d I χ H) (src : Smem_d I c H S)
    {Q R b : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (v : Fin 2 → (smdl_structure_l I (R := S) src.1.2.1).Domain)
    (hw : M.IsOmega (v 0).val) (hκ : M.IsOrdinal (v 1).val)
    (wχ : M.mem (v 0).val χ) (wd : Woodin_d I η)
    (O : Cond_order_d M Q.val R.val Q.val)
    (data : Co_levy_ma_order_d I (v 0).val (v 1).val η Q.val R.val)
    (budget : Co_precip_power_budget_d I (v 1).val χ Q.val)
    (bQ : M.mem b.val Q.val) (bz : b.val ≠ Q.val) :
    let L := smdl_structure_l I (R := S) src.1.2.1
    ∃ s : Fin 2 → L.Domain, (∀ i, Check_d L b (v i) (s i)) ∧
      Forces_d L Q R Q co_prepared_precip_m ⟨s,fun _ => Q⟩ b := by
  obtain_dep ⟨s,check⟩ := Classical.axiomOfChoice (fun i =>
    co_slice_check_l CM hw reg.isLimitOrdinal wχ hH src bQ (v i))
  obtain ⟨μ,hμ⟩ := ng_name_exists_l M Z Q.val H
  let ρ : Env M 11 := ⟨fun i => [(v 0).val,(v 1).val,η,χ,H,Q.val,R.val,b.val,μ,(s 0).val,(s 1).val].get i,
    fun _ => μ⟩
  let t : Fin 11 → Term 11 := .bound
  let f : Fin 3 → Term 11 := Fin.cases (.bound 8) (Fin.cases (.bound 9) (fun _ => .bound 10))
  let α : Formula 1 11 :=
    .conj (co_levy_slice_data_m t) (co_precip_cut_extra_m (.bound 1) (.bound 2) (.bound 3) (.bound 5))
  have ac : α.FreeClosed :=
    ⟨co_levy_slice_data_m_freeClosed t (fun _ => rfl),co_precip_cut_extra_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩
  let φ := lr_rel_m co_prepared_precip_m (.bound 0) (fun i => .bound i.succ)
  have closed : φ.FreeClosed := lr_rel_closed_l _ co_prepared_precip_closed_l _ _ rfl (fun _ => rfl)
  have fc : ∀ i, (f i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (fun _ => rfl))
  have valid (N : Structure.{u}) (CN : N.Models ZFC) (ZN : N.Models ZF) (σ : Env N 11)
      (ord : Cond_order_d N (σ.bound 5) (σ.bound 6) (σ.bound 5)) (premise : Formula.satisfies σ α)
      {U : N.Domain → Prop} (g : Generic_d N (σ.bound 5) (σ.bound 6) (σ.bound 5) U) (bu : U (σ.bound 7))
      (ξ : Env (extension_l N ZN (σ.bound 5) (σ.bound 6) (σ.bound 5) U) 3)
      (hx : ∀ i, Qval_d N (σ.bound 5) (σ.bound 6) (σ.bound 5) U ((f i).eval σ) (ξ.bound i)) :
      Formula.satisfies ξ φ := by
    let In := kp_pair_l (ZF.modelsKP ZN)
    have input := (Formula.satisfies_conj_iff σ _ _).mp premise
    obtain_dep ⟨hw,rχ,wχ,hH,qH,data,hμ,cw,cκ,sw,sκ⟩ :=
      (co_levy_slice_data_sat_l In CN.1 σ t).mp input.1
    obtain_dep ⟨hk,wd,budget⟩ := (co_precip_cut_extra_sat_l In CN.1 σ (.bound 1) (.bound 2)
      (.bound 3) (.bound 5)).mp input.2
    let E := extension_l N ZN (σ.bound 5) (σ.bound 6) (σ.bound 5) U
    let Y := ξ.bound 0
    let ZE := preserves_zf_l ord ZN g
    obtain_dep ⟨e,ev,ef,ei⟩ := check_map_l ord ZN g bu
    have get := ng_value_l ord ZN g hμ (hx 0)
    obtain_dep ⟨rc,layer⟩ := h_generic_l ord CN g hw rχ wχ hH qH bu e ei ef ev get
    obtain_dep ⟨w,k,J,gw,gk,ns,prec⟩ := co_levy_ma_order_precipitous_l CN wd data ord g
    have ew : w = e (σ.bound 0) := gw.unique_l ord ZN g ⟨σ.bound 7,σ.bound 9,bu,cw,ev _ _ cw⟩
    have ek : k = e (σ.bound 1) := gk.unique_l ord ZN g ⟨σ.bound 7,σ.bound 10,bu,cκ,ev _ _ cκ⟩
    have xw : ξ.bound 1 = w := (qval_unique_l (hx 1) (ev _ _ cw)).trans ew.symm
    have xk : ξ.bound 2 = k := (qval_unique_l (hx 2) (ev _ _ cκ)).trans ek.symm
    have wo : E.IsOmega w := ew.symm ▸ image_omega_l (hEN := ZE.1) e ei ef ZN
      (internal_foundation_l ord ZN g) hw (fun A => KP.difference_exists_d (ZF.modelsKP ZE) A (e (σ.bound 0)))
    have wkχ : E.mem w (e (σ.bound 3)) := ew.symm ▸ (image_member_l e ei ef).mpr wχ
    have kY : E.mem k Y := xk ▸ (get _).mpr ⟨σ.bound 10,sκ,hx 2⟩
    obtain_dep ⟨P,pow,pY⟩ := co_precip_power_value_l CN ord g bu e ei ef ev hk budget Y rc.isLimitOrdinal layer
    have pow' : E.IsPowerSetOf P k := ek.symm ▸ pow
    obtain_dep ⟨wY,jY,ns₀,prec₀⟩ := co_hchi_ns_precipitous_l ZE rc.isLimitOrdinal layer wo wkχ kY pow' pY ns prec
    let ny : Nonempty {x : E.Domain // E.mem x Y} := ⟨⟨k,kY⟩⟩
    let ζ : Env (rt_model_l (M := E) Y ny) 2 := ⟨Fin.cases ⟨w,wY⟩ (fun _ => ⟨k,kY⟩),fun _ => ⟨w,wY⟩⟩
    have tr := ng_transitive_l ord ZN g (ZF.h_transitive_l In ZN hH) get
    let CE := preserves_zfc_l ord CN g
    let IE := kp_pair_l (ZF.modelsKP ZE)
    obtain_dep ⟨w₁,k₁,_,w₁v,k₁v,_,prepared⟩ := co_levy_ma_order_extension_l CN data ord g
    have wEq : w₁ = w := w₁v.unique_l ord ZN g gw
    have kEq : k₁ = k := k₁v.unique_l ord ZN g gk
    have hartogs : E.IsHartogsNumber IE k w := wEq ▸ kEq ▸ prepared.2.1
    obtain_dep ⟨i,ii⟩ := ZF.exists_identityBijection ZE IE w
    have wk := (hartogs.2 w (wo.isOrdinal (ZF.modelsKP ZE))).mpr ⟨i,ii.1⟩
    have regular := ZFC.hartogs_regular_l IE CE wo ⟨ZF.omega_cardinal_l IE ZE wo,i,ii.1⟩ hartogs
    let L := rt_model_l (M := E) Y ny
    have full (a : L.Domain) x : E.mem x a.val ↔ ∃ q : L.Domain, L.mem q a ∧ q.val = x := by
      constructor
      · intro h
        let q : L.Domain := ⟨x,tr a.val a.property x h⟩
        exact ⟨q,h,rfl⟩
      · rintro ⟨q,h,rfl⟩
        exact h
    have cover (A : E.Domain) (sub : E.MemberSubset A k) : ∃ a : L.Domain, a.val = A :=
      ⟨⟨A,ZF.h_subsets_l IE ZE rc.isLimitOrdinal layer kY A sub⟩,rfl⟩
    have ext := rt_model_ext_l ZE.1 tr ny
    have ideal := (il_ideal_image_l (fun x : L.Domain => x.val) (fun _ _ h => Subtype.ext h) full
      (κ := ⟨k,kY⟩) (J := ⟨J,jY⟩) cover).mpr
      ⟨ns_is_ideal_l IE ZE wo wk regular ns,ns_nonprincipal_l (ZF.modelsKP ZE) regular.isLimitOrdinal ns⟩
    have normal := il_normal_reflect_l ext ZE.1 (fun a : L.Domain => a.val) (fun _ _ h => Subtype.ext h) full
      (κ := ⟨k,kY⟩) (J := ⟨J,jY⟩) cover (ns_normal_l IE CE wo wk regular ns)
    have sat : Formula.satisfies ζ co_prepared_precip_m :=
      (co_prepared_precip_formula_sat_l ext ζ (.bound 0) (.bound 1)).mpr
        ⟨⟨J,jY⟩,ns₀,ideal.1,ideal.2,normal,prec₀⟩
    exact (sc_relative_sat_l tr ny co_prepared_precip_m co_prepared_precip_closed_l ζ ξ (.bound 0)
      (fun i => .bound i.succ) rfl (Fin.cases xw (Fin.cases xk (fun i => Fin.elim0 i)))).mpr sat
  have input : Formula.satisfies ρ α := (Formula.satisfies_conj_iff ρ _ _).mpr
    ⟨(co_levy_slice_data_sat_l I Z.1 ρ t).mpr
      ⟨hw,reg,wχ,hH,Q.property,data,hμ,(check 0).2.1,(check 1).2.1,(s 0).property,(s 1).property⟩,
      (co_precip_cut_extra_sat_l I Z.1 ρ (.bound 1) (.bound 2) (.bound 3) (.bound 5)).mpr ⟨hκ,wd,budget⟩⟩
  have names : ∀ i, Name_d M Q.val ((f i).eval ρ) := Fin.cases hμ.1
    (Fin.cases (check 0).2.2 (fun _ => (check 1).2.2))
  have force := forces_of_countable_generics_l (Γ := ZFC) φ closed α ac f (.bound 5) (.bound 6) (.bound 5) (.bound 7)
    fc rfl rfl rfl rfl (fun N ZN CN _ σ ord _ _ _ h U g bu ξ hx => valid N CN ZN σ ord h g bu ξ hx)
    Z CM ρ O names bQ bz input
  have q : (fun i => (f i).eval ρ) = Fin.cases μ (fun i => (s i).val) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  rw [q] at force
  exact ⟨s,fun i => (check i).1,co_slice_force_l CM hw reg.isLimitOrdinal wχ hH src O bQ bz hμ co_prepared_precip_m
    co_prepared_precip_closed_l ⟨s,fun _ => Q⟩ (fun i => (check i).2.2) force⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationPrecipForce
