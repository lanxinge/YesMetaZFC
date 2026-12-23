import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterProgram
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSupportBound
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
open scoped YesMetaZFC.Tactic.Slim

/-! # 由指定参数单值生成时的纯理论对角缺失
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_md_enum_d / ra_md_enum_m (n P f) in M using k,k.1 :=
  ⟪KP.n0_sat_l(n) ∧ Fn0_d(n,P,f) ∧ ∀ x ∈ P, ∃ i ∈ n, rd_entry0_sat_l(i,x,f) ∧
    ∀ j ∈ n, rd_entry0_sat_l(j,x,f) → Formula.satisfies_extensionalEq_iff_eq(j,i)⟫

private theoremₛ ra_md_enum_delta_l {d} (n P f : Term d) : (ra_md_enum_m n P f).IsDelta0 :=
  .conj (KP.n0_delta_l _) (.conj (fn0_delta_l ..)
    (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)))))))

private theoremₛ Ra_md_enum_d.bij_l (k : M.Models KP) {n P f} (h : Ra_md_enum_d n P f) :
    M.IsSetBijectionFromTo (kp_pair_l k) f n P := by
  have fn := fn0_function_l k h.2.1
  refine ⟨⟨fn,?_⟩,fun x hx => (h.2.2 x hx).imp fun i hi => ⟨hi.1,hi.2.1⟩⟩
  intro i j x ix jx
  balance via [h.2.2 x (fn.output_mem_of_pairMember ix)]

private theoremₛ ra_md_enum_of_l (Z : M.Models ZF) {ω n P f} (hw : M.IsOmega ω) (nw : M.mem n ω)
    (h : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f n P) : Ra_md_enum_d n P f := by
  haveₛ⟨ω',hw',nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  refine ⟨(nat n).mp ((hw'.eq_l Z.1 hw).symm ▸ nw),by balance [fn0_of_function_l, h.1.1] ,?_⟩
  intro x hx
  haveₛ⟨i,in',ix⟩ := h.2 x hx
  exact ⟨i,in',ix,fun j _ jx => h.1.2 j i x jx ix⟩

private theoremₛ ra_md_enum_length_l (Z) {ω n m P f g} (hw nw) (mw : M.mem m ω)
    (hf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f n P)
    (hg : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g m P) : n = m := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have le {n m f g} (f' : M.IsSetBijectionFromTo I f n P) (g' : M.IsSetBijectionFromTo I g m P) : M.CardinalLessOrEqual I n m := by
    obtainₛ G, inv, _ := ⟪invₛ(g)⟫
    exact ZF.exists_compositionInjection Z I f'.1 inv.1
  rcases KP.ordinal_trichotomy_l k (ow.mem nw) (ow.mem mw) with e | nm | mn
  · exact e
  · exact (ZF.finite_ordinal_not_le_l I Z hw m mw n nm (le hg hf)).elim
  · exact (ZF.finite_ordinal_not_le_l I Z hw n nw m mn (le hf hg)).elim

variable (k : M.Models KP) in
private set_predicate Ra_md_pack_d / ra_md_pack_m (P n f b s) in M using k,k.1 :=
  ⟪Ra_md_enum_d(n,P,f) ∧ P ⊆ b ∧ (num0_sat_l[0] (b) ∨ ∃ a ∈ P, KP.succ0_sat_l(b,a)) ∧ Ra_fs_append_d(n,f,s,b)⟫

private theoremₛ ra_md_pack_delta_l {d} (P n f b s : Term d) : (ra_md_pack_m P n f b s).IsDelta0 :=
  .conj (ra_md_enum_delta_l ..) (.conj (.atom ..)
    (.conj (.disj (num0_delta_l ..) (.existsMem _ (KP.succ0_delta_l ..))) (ra_fs_append_delta_l ..)))

private theoremₛ Ra_md_pack_d.assignment_l (Z) {ω P n f b s ρ m}
    (hw) (lim : M.IsLimitOrdinal ρ) (small : M.MemberSubset P ρ)
    (nw) (nm : M.SuccessorOf m n) (h : Ra_md_pack_d P n f b s) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m ρ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have br : M.mem b ρ := h.2.2.1.elim (fun e => ra_limit_omega_l Z hw lim b (num_mem_l Z.1 hw e))
    (fun ⟨a,aP,ab⟩ => oc_succ_in_lim_l k lim (small a aP) ab)
  let fn := (h.1.bij_l k).1.1.mono_target_l I small
  haveₛ⟨t,ft,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem nw) nm fn br
  haveₛ⟨q,kq⟩ := I.total n b
  have eq := Z.1.eq_of_same_members t s fun x =>
    ((ra_fs_append_of_l k fn.1.1 ft.1.1 app).mem_l kq Z.1 x).trans (h.2.2.2.mem_l kq Z.1 x).symm
  exact eq ▸ ft

variable {ω X c B R j Q P u x y z i n f b s t q ρ : M.Domain}
variable {Φ : M.Domain → M.Domain → M.Domain → Prop} {g : Ru_kind M}

/-- 在第 j 列读第 j 行。允许对同一有限参数集使用不同的枚举。 -/
private def Rp_flip_d (X : M.Domain)
    (Φ : M.Domain → M.Domain → M.Domain → Prop) (j P v : M.Domain) : Prop :=
  ∃ Q, M.mem Q X ∧ ∃ n, M.mem n X ∧ ∃ f, M.mem f X ∧ ∃ b, M.mem b X ∧
  ∃ s, M.mem s X ∧ ∃ t, M.mem t X ∧ ∃ q, M.mem q X ∧
    (Ra_md_pack_d P n f b s ∧ KPair_d M t j s ∧ KPair_d M q j t ∧ ¬ M.mem q Q) ∧ Φ Q P v

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
include Z hs tr

private theoremₛ rp_flip_l
    (test : Rp_form_d hs (l := 3) (fun v => Φ (v 0) (v 1) (v 2))) :
    Rp_form_d hs (l := 3) (fun v => Rp_flip_d X Φ (v 0) (v 1) (v 2)) := by
  have rules := rp_closed_l hs
  have tag : Rp_form_d hs (l := 10) (fun v => Ra_md_pack_d (v 8) (v 5) (v 4) (v 3) (v 2) ∧
      KPair_d M (v 1) (v 7) (v 2) ∧ KPair_d M (v 0) (v 7) (v 1) ∧ ¬ M.mem (v 0) (v 6)) := by
    refine rp_delta_l Z hs tr
      (set! (q t s b f n Q j P _) ⟪⌜ra_md_pack_m⌝ₚ(P,n,f,b,s) ∧ ⌜kpair0_m⌝ₚ(t,j,s) ∧
        ⌜kpair0_m⌝ₚ(q,j,t) ∧ q ∉ Q⟫)
      (.conj (ra_md_pack_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.neg (.mem ..)))))
      (by closedₛ) ?_
    intro v
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,
      ra_md_pack_sat_l k,kpair0_sat_l Z.1]
    rfl
  let arg : Fin 3 → Fin 10 := fun i => [6,8,9].get i
  have both := rules.conj tag (rules.rename test arg)
  exact rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex both))))))

/-- 固定参数包 u 若能用低序数单值生成全层，其在投射界上的纯理论必缺失。
后继行把低级见证放进默认值中，反查时只需要它见证的那个取值唯一。 -/
theoremₛ Rp_gen_d.missing_l (hw : M.IsOmega ω) (cl : Rd_closed_d X)
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X)
    (gen : Rp_gen_d ω ρ hs g u)
    (table : ∀ z, M.mem z Q ↔ ∃ v, M.mem v X ∧ Rp_default_d X g u v ∧ Ra_mc_row_d k ω c X ρ v z) :
    ¬ M.mem Q X := by
  intro qX
  have ωρ := hw.subset_limitOrdinal k lim
  have nat y (yw : M.mem y ω) := low y (ωρ y yw)
  haveₛ⟨P,pX,fin,small,Φ,test,one⟩ := gen Q qX
  haveₛ⟨ψ,s1,hc,read⟩ := rp_flip_l Z hs tr (Φ := Φ) test
  let N := smdl_structure_l I (R := R) hs.1.2.1
  haveₛ⟨v,vw,len⟩ := fin
  haveₛ⟨m,F,mw,_,fe⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) vw len
  have bound := rp_support_bound_l Z hw lim ⟨v,vw,len⟩ small
  haveₛ⟨d,n,G,r,i,l,hd,iw,lw,ml,compile⟩ := pr_s1_finite_value_l I Z hw mw s1 hc
  haveₛ⟨v,vcode⟩ := sc_num_exists_l I Z hw hd.1
  haveₛ⟨j,idx⟩ := oc_pair_exists_l I Z ((hw.isOrdinal k).mem (sc_num_natural_l I Z hw vcode)) ((hw.isOrdinal k).mem iw)
  have jr := ωρ j (oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw vcode) iw idx)
  let L := ∃ u', M.mem u' X ∧ Rp_default_d X g u u' ∧ Rp_flip_d X Φ j P u'
  -- 无论枚举怎样选，同一个查询编号都判定同一条翻转命题 L。
  have query {n f b S t q} (pack : Ra_md_pack_d P n f b S) (kt : KPair_d M t j S) (kq : KPair_d M q j t) :
      M.mem q Q ↔ L := by
    haveₛ⟨ω',hw',nat'⟩ := KPi.exists_omega_l K
    have nw : M.mem n ω := hw'.eq_l Z.1 hw ▸ (nat' n).mpr pack.1.1
    have en := pack.1.bij_l k
    obtain rfl := ra_md_enum_length_l Z hw nw mw en fe
    haveₛ fS := pack.assignment_l via [mw]
    refine (table q).trans (exists_congr fun a => and_congr_right fun ax => and_congr_right fun _ => ?_)
    haveₛ⟨T,code⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := ρ) (p := a) hw
    have entry : M.mem q T ↔ Rd_entry_d j t T :=
      ⟨fun h => ⟨q,kq,h⟩,fun ⟨q',kq',h⟩ => kpair_unique_l M Z.1 kq' kq ▸ h⟩
    have law := compile en.1.1 en.2 pack.2.1 (fS.mono_target_l I low)
      (fun _ _ => pack.2.2.2.entry_l Z.1) hs tr ax pX ⟨j,low j jr⟩
    let η : Env N 3 := ⟨fun i => [⟨j,low j jr⟩,⟨P,pX⟩,⟨a,ax⟩].get i,fun _ => ⟨a,ax⟩⟩
    exact (code q).symm.trans (entry.trans ((code.section_l Z hw kt lw fS iw idx vcode hd).trans
      ((and_iff_right jr).trans (law.trans (read η)))))
  by_cases sat : L
  · obtain ⟨a,ax,def',Q',qx,_,_,_,_,_,_,_,_,_,_,_,_,⟨pack,kt,kq,no⟩,hit⟩ := id sat
    obtain rfl := (one _ qx).mp ⟨a,ax,def',hit⟩
    exact no ((query pack kt kq).mpr sat)
  haveₛ⟨a,ax,def',hit⟩ := (one Q qX).mpr rfl
  haveₛ⟨b,br,cap,tail⟩ := bound
  haveₛ⟨S,fS,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem mw) ml (fe.1.1.mono_target_l I small) br
  have pack : Ra_md_pack_d P m F b S :=
    ⟨ra_md_enum_of_l Z hw mw fe,cap,tail,ra_fs_append_of_l k fe.1.1.1.1 fS.1.1 app⟩
  have fX := rd_finite_seq_mem_l Z hw cl (nat m mw) mw (fe.1.1.mono_target_l I fun x xp => tr P pX x xp)
  haveₛ sX := rd_finite_seq_mem_l via [nat l lw, fS.mono_target_l I low]
  haveₛ⟨t,kt⟩ := I.total j S
  have tX := cl .opair j S j (low j jr) sX (low j jr) t (rd_opair_value_l Z.1 kt)
  haveₛ⟨q,kq⟩ := I.total j t
  have rX := cl .opair j t j (low j jr) tX (low j jr) q (rd_opair_value_l Z.1 kq)
  exact sat ⟨a,ax,def',Q,qX,m,nat _ mw,F,fX,b,low _ br,S,sX,t,tX,q,rX,
    ⟨pack,kt,kq,fun h => sat ((query pack kt kq).mp h)⟩,hit⟩

omit tr in
theoremₛ Ra_mc_d.not_mem_of_generated_l {A α}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (cl : Ra_closed_d B X)
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X) (ux : M.mem u X)
    (code : Ra_mc_d k ω c X ρ u Q) (gen : Ra_r1_gen_d k ω c X ρ u) : ¬ M.mem Q X := by
  have names := gen.pure_l Z hw oa lx hs cl lim low ux
  refine names.missing_l Z hs (ja_value_trans_l K lx) hw cl.1 lim low fun z =>
    (code z).trans ⟨fun h => ⟨u,ux,rfl,h⟩,?_⟩
  rintro ⟨v,_,eq,h⟩
  change v = u at eq
  exact eq ▸ h

end YesMetaZFC.SetTheory.InnerModel
