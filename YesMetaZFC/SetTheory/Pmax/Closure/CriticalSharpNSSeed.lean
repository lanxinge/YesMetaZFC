import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNSCanonical
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerSeed
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerExternal

/-! # 原 NS 泛型超幂的低秩种子截口 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 定义原始商的地面超滤条件直接来自实际 NS 泛型。 -/
theorem cl_ns_filter_l {Ω J Q R : M.Domain} {U : M.Domain → Prop}
    (kp : M.Models KP) (lim : M.IsLimitOrdinal Ω) (id : Id_ideal_d Ω J) (ns : Ns_ideal_d Ω J)
    (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) : Nu_filter_d Ω U := by
  refine ⟨fun a ha => ((pos a).mp (gen.proper a ha).1).1,
    cl_ns_club_l kp id ns pos order gen (oc_self_club_l lim),?_,?_,?_⟩
  · intro a b ha hb
    obtain ⟨c,hc,ca,cb⟩ := gen.directed a b ha hb
    exact ⟨c,hc,((order c a).mp ca).2.2,((order c b).mp cb).2.2⟩
  · intro a ha
    obtain ⟨i,hi,_⟩ := ((ns_pos_iff_stationary_l ns a).mp ((pos a).mp (gen.proper a ha).1)).2
      Ω (oc_self_club_l lim)
    exact ⟨i,hi⟩
  · intro a b asub comp
    by_cases hb : U b
    · exact .inr hb
    · exact .inl ((id_generic_decides_l kp id pos order gen asub comp).mpr hb)

/-- 在原始商中，同值证书和代表等价完全一致。 -/
theorem cl_ns_rep_eq_l {Ω : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U) (f g : Nu_rep_m I Ω) :
    Cl_ns_eq_d U f.graph g.graph ↔ nu_pred_class_l I hU f = nu_pred_class_l I hU g := by
  apply Iff.trans ?_ (nu_pred_class_eq_l I hU f g).symm
  refine ⟨?_,?_⟩
  · rintro ⟨A,hA,v⟩
    exact ⟨A,hA,fun i hi => (v i hi).elim fun x h => ⟨x,x,h.1,h.2,rfl⟩⟩
  · rintro ⟨A,hA,v⟩
    exact ⟨A,hA,fun i hi => (v i hi).elim fun x ⟨y,ix,iy,eq⟩ => ⟨x,ix,eq.symm ▸ iy⟩⟩

/-- 对 Ω 编号的实际地面集合，取其逐点编号初段作为一条原超幂代表。
    此代表的全部直接成员精确是地面成员的常值类。 -/
theorem cl_ns_seed_member_l {ω Ω J Q R X A e : M.Domain} {U : M.Domain → Prop}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (reg : M.IsRegularCardinal I Ω) (ns : Ns_ideal_d Ω J)
    (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) (en : M.IsSetInjectionFromTo I e X Ω) (sub : M.MemberSubset A X)
    {s : Nu_rep_m I Ω} (seed : Nu_seed_d Z A e s) (f : Nu_rep_m I Ω) :
    Cl_ns_lt_d U f.graph s.graph ↔ ∃ x, M.mem x A ∧ ∃ c : Nu_rep_m I Ω,
      Nu_const_d I x c ∧ Cl_ns_eq_d U f.graph c.graph := by
  have id := ns_is_ideal_l I Z hw wΩ reg ns
  have normal := ns_normal_l I CM hw wΩ reg ns
  have uΩ A (hA : U A) : M.MemberSubset A Ω := ((pos A).mp (gen.proper A hA).1).1
  constructor
  · rintro ⟨D,hD,read⟩
    have small i (hi : M.mem i D) : ∃ a β, Rd_entry_d i a f.graph ∧ M.mem a A ∧ Rd_entry_d a β e ∧ M.mem β i := by
      obtain ⟨a,b,ia,ib,ab⟩ := read i hi
      obtain ⟨ha,β,aβ,βi⟩ := (seed i b ib a).mp ab
      exact ⟨a,β,ia,ha,aβ,βi⟩
    obtain ⟨v,vr⟩ := ZF.exists_restriction Z I f.graph D
    have vd := vr.isDomainOf f.domain (uΩ D hD)
    have vf : M.IsSetFunctionFromTo I v D X := ⟨vr.isSetFunction f.function,vd,fun i hi =>
      (small i hi).elim fun a ⟨β,ia,ha,aβ,_⟩ => ⟨a,sub a ha,(vr.2 i a).mpr ⟨hi,ia⟩⟩⟩
    obtain ⟨r,rf,rs⟩ := ZF.exists_compositionFunction Z I vf en.1
    have back i β (iβ : Rd_entry_d i β r) : M.mem i D ∧ ∃ a, Rd_entry_d i a f.graph ∧ Rd_entry_d a β e := by
      obtain ⟨hi,a,ia,aβ⟩ := (rs i β).mp iβ
      exact ⟨hi,a,((vr.2 i a).mp ia).2,aβ⟩
    have regress i β (iβ : Rd_entry_d i β r) : M.mem β i := by
      obtain ⟨hi,a,ia,aβ⟩ := back i β iβ
      obtain ⟨b,η,ib,_,bη,ηi⟩ := small i hi
      exact (en.1.1.2 a η β ((f.function.2 i b a ib ia) ▸ bη) aβ) ▸ ηi
    obtain ⟨β,F,_,hF,FD,fiber⟩ := id_generic_normal_kp_l K normal pos order gen hD
      (fn0_of_function_l K rf) (fun i b _ h => regress i b h)
    obtain ⟨i,iF,_⟩ := ((ns_pos_iff_stationary_l ns F).mp ((pos F).mp (gen.proper F hF).1)).2
      Ω (oc_self_club_l reg.isLimitOrdinal)
    obtain ⟨_,a,ia,aβ⟩ := back i β (fiber i iF)
    obtain ⟨b,_,ib,bA,_,_⟩ := small i (FD i iF)
    have aA := (f.function.2 i b a ib ia) ▸ bA
    obtain ⟨c,hc⟩ := nu_const_exists_l I Z (κ := Ω) a
    refine ⟨a,aA,c,hc,F,hF,fun i hi => ?_⟩
    obtain ⟨_,x,ix,xβ⟩ := back i β (fiber i hi)
    exact ⟨a,(en.2 x a β xβ aβ) ▸ ix,hc i (uΩ F hF i hi)⟩
  · rintro ⟨a,aA,c,hc,D,hD,same⟩
    obtain ⟨β,βΩ,aβ⟩ := en.1.2.2 a (sub a aA)
    obtain ⟨T,club,read⟩ := oc_tail_club_l K reg.isLimitOrdinal βΩ
    have hT := cl_ns_club_l K id ns pos order gen club
    obtain ⟨F,hF,FD,FT⟩ := gen.directed D T hD hT
    refine ⟨F,hF,fun i hi => ?_⟩
    have iΩ := uΩ F hF i hi
    obtain ⟨x,ix,cx⟩ := same i (((order F D).mp FD).2.2 i hi)
    obtain ⟨b,ib⟩ := s.total_l I iΩ
    have eq := c.function.2 i x a cx (hc i iΩ)
    have βi := ((read i).mp (((order F T).mp FT).2.2 i hi)).2
    exact ⟨a,b,eq ▸ ix,ib,(seed i b ib a).mpr ⟨aA,β,aβ,βi⟩⟩

/-- 地面的任意 Ω 子集在原泛型超幂里都有一个逐点可读的截面。 -/
theorem cl_ns_subset_seed_l {ω Ω J Q R A : M.Domain} {U : M.Domain → Prop}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (reg : M.IsRegularCardinal I Ω) (ns : Ns_ideal_d Ω J)
    (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) (sub : M.MemberSubset A Ω) :
    ∃ s : Nu_rep_m I Ω, ∀ f : Nu_rep_m I Ω,
      Cl_ns_lt_d U f.graph s.graph ↔ ∃ x, M.mem x A ∧ ∃ c : Nu_rep_m I Ω,
        Nu_const_d I x c ∧ Cl_ns_eq_d U f.graph c.graph := by
  obtain ⟨e,id⟩ := ZF.exists_identityBijection Z I Ω
  obtain ⟨s,seed⟩ := nu_seed_rep_l Z (κ := Ω) (A := A) (e := e)
  exact ⟨s,cl_ns_seed_member_l CM hw wΩ reg ns pos order gen id.1 sub seed⟩

/-- 以实际恒等函数作种子，原始超幂的序数 Ω 以下恰有原 Ω 的常值类。 -/
theorem cl_ns_id_seed_l {ω Ω J Q R : M.Domain} {U : M.Domain → Prop}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (reg : M.IsRegularCardinal I Ω) (ns : Ns_ideal_d Ω J)
    (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) :
    ∃ s : Nu_rep_m I Ω, (∀ i, M.mem i Ω → Rd_entry_d i i s.graph) ∧ ∀ f : Nu_rep_m I Ω,
      Cl_ns_lt_d U f.graph s.graph ↔ ∃ x, M.mem x Ω ∧ ∃ c : Nu_rep_m I Ω,
        Nu_const_d I x c ∧ Cl_ns_eq_d U f.graph c.graph := by
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => Ω⟩
  have sat i a : BinarySchema.identityValue.denote ρ i a ↔ i = a := Formula.denote_identityValue_iff Z.1 ..
  obtain ⟨e,ef,raw⟩ := ZF.exists_setFunctionFromTo_of_denote Z I BinarySchema.identityValue ρ
    (source := Ω) (target := Ω) (fun i _ => ⟨i,(sat i i).mpr rfl⟩)
    (fun i _ x y hx hy => ((sat i x).mp hx).symm.trans ((sat i y).mp hy)) (fun i a hi ha => (sat i a).mp ha ▸ hi)
  let s : Nu_rep_m I Ω := ⟨e,ef.1,ef.2.1⟩
  have read i a : Rd_entry_d i a s.graph ↔ M.mem i Ω ∧ i = a := (raw i a).trans (and_congr_right fun _ => sat i a)
  have inj : M.IsSetInjectionFromTo I e Ω Ω := ⟨ef,fun x y a hx hy =>
    ((read x a).mp hx).2.trans ((read y a).mp hy).2.symm⟩
  have diag i (hi : M.mem i Ω) : Rd_entry_d i i s.graph := (read i i).mpr ⟨hi,rfl⟩
  have seed : Nu_seed_d Z Ω e s := by
    intro i y iy x
    obtain ⟨iΩ,e⟩ := (read i y).mp iy
    constructor
    · intro xy
      have xi : M.mem x i := e.symm ▸ xy
      have xΩ := reg.isCardinal.1.transitive i iΩ x xi
      exact ⟨xΩ,x,diag x xΩ,xi⟩
    · rintro ⟨_,β,xβ,βi⟩
      exact e ▸ ((read x β).mp xβ).2.symm ▸ βi
  exact ⟨s,diag,cl_ns_seed_member_l CM hw wΩ reg ns pos order gen inj (fun _ h => h) seed⟩

/-- 在同一个原始 NS 商中，恒等类的全成员是 Ω 的原常值像。每个地面 Ω 子集由
    它的常值像和恒等类的交恢复，并且交的全部成员逐点对应。 -/
theorem cl_ns_raw_subsets_l {ω Ω J Q R : M.Domain} {U : M.Domain → Prop}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (reg : M.IsRegularCardinal I Ω) (ns : Ns_ideal_d Ω J)
    (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) :
    ∃ hU : Nu_filter_d Ω U,
      let N := nu_pred_structure_l I hU Z
      N.Models ZFC ∧ ∃ s : Nu_rep_m I Ω,
        (∀ i, M.mem i Ω → Rd_entry_d i i s.graph) ∧
        (∀ q, N.mem q (nu_pred_class_l I hU s) ↔ ∃ x, M.mem x Ω ∧ Nu_pred_image_d I hU x q) ∧
        ∀ A, M.MemberSubset A Ω → ∃ p t : N.Domain,
          Nu_pred_image_d I hU A p ∧ (∀ q, N.mem q t ↔ N.mem q (nu_pred_class_l I hU s) ∧ N.mem q p) ∧
          ∀ q, N.mem q t ↔ ∃ x, M.mem x A ∧ Nu_pred_image_d I hU x q := by
  have id := ns_is_ideal_l I Z hw wΩ reg ns
  let hU := cl_ns_filter_l K reg.isLimitOrdinal id ns pos order gen
  let N := nu_pred_structure_l I hU Z
  have model := nu_pred_models_zfc_l hU CM
  obtain ⟨s,diag,seed⟩ := cl_ns_id_seed_l CM hw wΩ reg ns pos order gen
  let d : N.Domain := nu_pred_class_l I hU s
  have below (q : N.Domain) : N.mem q d ↔ ∃ x, M.mem x Ω ∧ Nu_pred_image_d I hU x q := by
    obtain ⟨f,rfl⟩ := Quotient.exists_rep q
    refine (seed f).trans ?_
    exact exists_congr fun x => and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ =>
      (cl_ns_rep_eq_l CM hU f c).trans eq_comm
  refine ⟨hU,model,s,diag,below,?_⟩
  intro A sub
  obtain ⟨p,hp⟩ := nu_pred_image_total_l I hU Z A
  obtain ⟨t,inter⟩ := KP.intersection_exists_d (ZF.modelsKP (ZFC.models_zf_l model)) d p
  refine ⟨p,t,hp,inter,fun q => (inter q).trans ⟨?_,?_⟩⟩
  · rintro ⟨qd,qp⟩
    obtain ⟨x,_,hx⟩ := (below q).mp qd
    exact ⟨x,(nu_pred_image_member_l I hU hx hp).mp qp,hx⟩
  · rintro ⟨x,hx,pair⟩
    exact ⟨(below q).mpr ⟨x,sub x hx,pair⟩,(nu_pred_image_member_l I hU pair hp).mpr hx⟩

end YesMetaZFC.SetTheory.Pmax
