import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalCut
import YesMetaZFC.SetTheory.Ideal.QuotientOrder
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerSeed
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerExternal

section _merged_0_CriticalSharpNSCanonical
/-! # 原 NS 泛型商中的规范序型截口 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 原代表在一个实际泛型成员上逐点同值。 -/
noncomputable def Cl_ns_eq_d (U : M.Domain → Prop) (f g : M.Domain) : Prop :=
  ∃ A, U A ∧ ∀ i, M.mem i A → ∃ a, Rd_entry_d i a f ∧ Rd_entry_d i a g

/-- 序数代表的严格成员比较在原泛型成员上读取。 -/
noncomputable def Cl_ns_lt_d (U : M.Domain → Prop) (f g : M.Domain) : Prop :=
  ∃ A, U A ∧ ∀ i, M.mem i A → ∃ a b, Rd_entry_d i a f ∧ Rd_entry_d i b g ∧ M.mem a b

/-- 原 NS 泛型包含每一个实在的地面俱乐部。 -/
theorem cl_ns_club_l (kp : M.Models KP) {Ω J Q R C : M.Domain} {U : M.Domain → Prop}
    (id : Id_ideal_d Ω J) (ns : Ns_ideal_d Ω J) (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) (club : Oc_club_d Ω C) : U C := by
  obtain_dep ⟨B,comp⟩ := KP.difference_exists_d kp C Ω
  have bJ := (ns B).mpr ⟨fun i hi => ((comp i).mp hi).1,C,club,fun i hi => ((comp i).mp hi).2⟩
  exact (id_generic_decides_l kp id pos order gen club.1.1 comp).mpr
    (fun bu => ((pos B).mp (gen.proper B bu).1).2 bJ)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 规范函数及每一取值的实际序型图。Hartogs 性只用于确认取值可数。 -/
theorem cl_ns_canonical_graph_l {ω Ω γ π : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (oγ : M.IsOrdinal γ) (pf : M.IsSetFunction I π) :
    ∃ f, Fn0_d Ω Ω f ∧ ∀ i a, Rd_entry_d i a f ↔ M.mem i Ω ∧ Cl_otp_d i γ π a := by
  obtain_dep ⟨f,fn,read⟩ := cl_canonical_exists_l K (ZF.separates_l Z) (κ := Ω) (p := π) oγ
  refine ⟨f,fn0_of_function_l K ⟨fn,?_,?_⟩,read⟩
  · intro i
    exact ⟨fun hi => by
      obtain_dep ⟨A,R,a,F,q⟩ := cl_slice_exists_l K (ZF.separates_l Z) (i := i) (p := π) oγ
      exact ⟨a,(read i a).mpr ⟨hi,A,R,F,q⟩⟩,fun ⟨a,ia⟩ => ((read i a).mp ia).1⟩
  · intro i hi
    obtain_dep ⟨A,R,a,F,q⟩ := cl_slice_exists_l K (ZF.separates_l Z) (i := i) (p := π) oγ
    exact ⟨a,cl_slice_hartogs_l K (hw.isOrdinal K) oγ hΩ hi pf.2 q,(read i a).mpr ⟨hi,A,R,F,q⟩⟩

/-- 原 NS 泛型商中，规范代表的严格序与地面序数一致。任一落在最高规范代表以下的
    Ω 值代表，都在该泛型上等同于某个较小序数的规范代表。 -/
theorem cl_ns_canonical_cut_l {ω Ω γ π J Q R : M.Domain} {U : M.Domain → Prop}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (reg : M.IsRegularCardinal I Ω) (wΩ : M.mem ω Ω)
    (oγ : M.IsOrdinal γ) (p : M.IsSetBijectionFromTo I π Ω γ) (ns : Ns_ideal_d Ω J)
    (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) :
    ∃ g, Fn0_d Ω Ω g ∧ Cl_canonical_d γ π g ∧
      (∀ β δ f h, M.IsOrdinal β → M.IsOrdinal δ → (δ = γ ∨ M.mem δ γ) → (β = γ ∨ M.mem β γ) →
        Fn0_d Ω Ω f → Fn0_d Ω Ω h → Cl_canonical_d β π f → Cl_canonical_d δ π h →
        (Cl_ns_lt_d U f h ↔ M.mem β δ)) ∧
      ∀ h, Fn0_d Ω Ω h → Cl_ns_lt_d U h g →
        ∃ β f, M.mem β γ ∧ Fn0_d Ω Ω f ∧ Cl_canonical_d β π f ∧ Cl_ns_eq_d U h f := by
  have sep : Sep_schema_d M := ZF.separates_l Z
  have id := ns_is_ideal_l I Z hw wΩ reg ns
  have normal := ns_normal_l I CM hw wΩ reg ns
  have ub A (hA : U A) : M.MemberSubset A Ω := ((pos A).mp (gen.proper A hA).1).1
  have meet A B (hA : U A) (hB : U B) : ∃ i, M.mem i A ∧ M.mem i B := by
    obtain_dep ⟨D,hD,dA,dB⟩ := gen.directed A B hA hB
    obtain_dep ⟨i,hi,_⟩ := ((ns_pos_iff_stationary_l ns D).mp ((pos D).mp (gen.proper D hD).1)).2
      Ω (oc_self_club_l reg.isLimitOrdinal)
    exact ⟨i,((order D A).mp dA).2.2 i hi,((order D B).mp dB).2.2 i hi⟩
  have tail n (hn : M.mem n Ω) : ∃ T, U T ∧ ∀ i, M.mem i T → M.mem n i := by
    obtain_dep ⟨T,club,read⟩ := oc_tail_club_l K reg.isLimitOrdinal hn
    exact ⟨T,cl_ns_club_l K id ns pos order gen club,fun i hi => ((read i).mp hi).2⟩
  have forward {β δ f h} (od : M.IsOrdinal δ) (dγ : δ = γ ∨ M.mem δ γ) (bd : M.mem β δ)
      (ff : Fn0_d Ω Ω f) (hf : Fn0_d Ω Ω h) (cf : Cl_canonical_d β π f) (ch : Cl_canonical_d δ π h) :
      Cl_ns_lt_d U f h := by
    have bγ : M.mem β γ := dγ.elim (fun he => he ▸ bd) (fun hd => oγ.transitive δ hd β bd)
    obtain_dep ⟨n,nΩ,np⟩ := p.2 β bγ
    obtain_dep ⟨T,hT,tr⟩ := tail n nΩ
    refine ⟨T,hT,fun i hi => ?_⟩
    have iΩ := ub T hT i hi
    obtain_dep ⟨a,_,ia⟩ := ff.2.1 i iΩ
    obtain_dep ⟨b,_,ib⟩ := hf.2.1 i iΩ
    obtain_dep ⟨A,R,F,q⟩ := cf i a ia
    obtain_dep ⟨D,S,G,r⟩ := ch i b ib
    obtain_dep ⟨v,hv,bv⟩ := r.2.2.2.function.2.1 β (r.carrier_l.mpr ⟨bd,n,tr i hi,np⟩)
    exact ⟨a,b,ia,ib,(cl_slice_point_l K sep od q r bv).symm ▸ hv⟩
  obtain_dep ⟨g,gf,gs⟩ := cl_ns_canonical_graph_l CM hw hΩ oγ p.1.1.1
  have cg : Cl_canonical_d γ π g := fun i a ia => ((gs i a).mp ia).2
  refine ⟨g,gf,cg,?_,?_⟩
  · intro β δ f h ob od dγ bγ ff hf cf ch
    refine ⟨?_,fun bd => forward od dγ bd ff hf cf ch⟩
    rintro ⟨A,hA,lt⟩
    rcases ob.trichotomy Z.1 od (KP.difference_exists_d K) (KP.intersection_exists_d K β δ) with eq | bd | db
    · have e := Z.1.eq_of_same_members β δ eq
      obtain_dep ⟨i,hi,_⟩ := meet A A hA hA
      obtain_dep ⟨a,b,ia,ib,ab⟩ := lt i hi
      obtain_dep ⟨D,S,F,q⟩ := cf i a ia
      obtain_dep ⟨E,T,G,r⟩ := ch i b ib
      exact (KP.mem_irrefl_d K b (cl_slice_unique_l K sep (e ▸ q) r ▸ ab)).elim
    · exact bd
    · obtain_dep ⟨B,hB,gt⟩ := forward ob bγ db hf ff ch cf
      obtain_dep ⟨i,ia,ib⟩ := meet A B hA hB
      obtain_dep ⟨x,y,ix,iy,xy⟩ := lt i ia
      obtain_dep ⟨y',x',iy',ix',yx⟩ := gt i ib
      have ex := (fn0_function_l K ff).1.2 i x' x ix' ix
      have ey := (fn0_function_l K hf).1.2 i y' y iy' iy
      have oy := hΩ.1.mem (hf.bound_l iy).2
      exact (KP.mem_irrefl_d K y (oy.transitive x xy y (ey ▸ ex ▸ yx))).elim
  · intro h hf lt
    obtain_dep ⟨A,hA,read⟩ := lt
    obtain_dep ⟨r,rf,regress,witness⟩ := cl_regressive_exists_l K sep hΩ.1 oγ (ub A hA) p.1.1.1
      (fn0_function_l K hf).1 (fun i hi => by
        obtain_dep ⟨a,b,ia,ib,ab⟩ := read i hi
        exact ⟨a,b,ia,cg i b ib,ab⟩)
    obtain_dep ⟨n,B,nΩ,hB,_,fiber⟩ := id_generic_normal_kp_l K normal pos order gen hA rf
      (fun _ _ _ h => regress _ _ h)
    obtain_dep ⟨β,bγ,nβ⟩ := p.1.1.2.2 n nΩ
    obtain_dep ⟨f,ff,fs⟩ := cl_ns_canonical_graph_l CM hw hΩ (oγ.mem bγ) p.1.1.1
    refine_pack ⟨β,f,bγ,ff,(fun i a ia => ((fs i a).mp ia).2),B,hB,fun i hi => ?_⟩
    obtain_dep ⟨a,_,ia⟩ := hf.2.1 i (ub B hB i hi)
    obtain_dep ⟨D,S,t,G,u,ba⟩ := witness i n a β (fiber i hi) ia nβ
    obtain_dep ⟨b,_,ib⟩ := ff.2.1 i (ub B hB i hi)
    obtain_dep ⟨E,T,F,q⟩ := ((fs i b).mp ib).2
    exact ⟨a,ia,cl_slice_point_l K sep oγ q u ba ▸ ib⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_CriticalSharpNSCanonical

section _merged_1_CriticalSharpNSSeed
/-! # 原 NS 泛型超幂的低秩种子截口 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 定义原始商的地面超滤条件直接来自实际 NS 泛型。 -/
theorem cl_ns_filter_l {Ω J Q R : M.Domain} {U : M.Domain → Prop}
    (kp : M.Models KP) (lim : M.IsLimitOrdinal Ω) (id : Id_ideal_d Ω J) (ns : Ns_ideal_d Ω J)
    (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) : Nu_filter_d Ω U := by
  refine ⟨fun a ha => ((pos a).mp (gen.proper a ha).1).1,
    cl_ns_club_l kp id ns pos order gen (oc_self_club_l lim),?_,?_,?_⟩
  · intro a b ha hb
    obtain_dep ⟨c,hc,ca,cb⟩ := gen.directed a b ha hb
    exact ⟨c,hc,((order c a).mp ca).2.2,((order c b).mp cb).2.2⟩
  · intro a ha
    obtain_dep ⟨i,hi,_⟩ := ((ns_pos_iff_stationary_l ns a).mp ((pos a).mp (gen.proper a ha).1)).2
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
      obtain_dep ⟨a,b,ia,ib,ab⟩ := read i hi
      obtain_dep ⟨ha,β,aβ,βi⟩ := (seed i b ib a).mp ab
      exact_pack ⟨a,β,ia,ha,aβ,βi⟩
    obtain_dep ⟨v,vr⟩ := ZF.exists_restriction Z I f.graph D
    have vd := vr.isDomainOf f.domain (uΩ D hD)
    have vf : M.IsSetFunctionFromTo I v D X := ⟨vr.isSetFunction f.function,vd,fun i hi =>
      (small i hi).elim fun a ⟨β,ia,ha,aβ,_⟩ => ⟨a,sub a ha,(vr.2 i a).mpr ⟨hi,ia⟩⟩⟩
    obtain_dep ⟨r,rf,rs⟩ := ZF.exists_compositionFunction Z I vf en.1
    have back i β (iβ : Rd_entry_d i β r) : M.mem i D ∧ ∃ a, Rd_entry_d i a f.graph ∧ Rd_entry_d a β e := by
      obtain_dep ⟨hi,a,ia,aβ⟩ := (rs i β).mp iβ
      exact ⟨hi,a,((vr.2 i a).mp ia).2,aβ⟩
    have regress i β (iβ : Rd_entry_d i β r) : M.mem β i := by
      obtain_dep ⟨hi,a,ia,aβ⟩ := back i β iβ
      obtain_dep ⟨b,η,ib,_,bη,ηi⟩ := small i hi
      exact (en.1.1.2 a η β ((f.function.2 i b a ib ia) ▸ bη) aβ) ▸ ηi
    obtain_dep ⟨β,F,_,hF,FD,fiber⟩ := id_generic_normal_kp_l K normal pos order gen hD
      (fn0_of_function_l K rf) (fun i b _ h => regress i b h)
    obtain_dep ⟨i,iF,_⟩ := ((ns_pos_iff_stationary_l ns F).mp ((pos F).mp (gen.proper F hF).1)).2
      Ω (oc_self_club_l reg.isLimitOrdinal)
    obtain_dep ⟨_,a,ia,aβ⟩ := back i β (fiber i iF)
    obtain_dep ⟨b,_,ib,bA,_,_⟩ := small i (FD i iF)
    have aA := (f.function.2 i b a ib ia) ▸ bA
    obtain_dep ⟨c,hc⟩ := nu_const_exists_l I Z (κ := Ω) a
    refine_pack ⟨a,aA,c,hc,F,hF,fun i hi => ?_⟩
    obtain_dep ⟨_,x,ix,xβ⟩ := back i β (fiber i hi)
    exact ⟨a,(en.2 x a β xβ aβ) ▸ ix,hc i (uΩ F hF i hi)⟩
  · rintro ⟨a,aA,c,hc,D,hD,same⟩
    obtain_dep ⟨β,βΩ,aβ⟩ := en.1.2.2 a (sub a aA)
    obtain_dep ⟨T,club,read⟩ := oc_tail_club_l K reg.isLimitOrdinal βΩ
    have hT := cl_ns_club_l K id ns pos order gen club
    obtain_dep ⟨F,hF,FD,FT⟩ := gen.directed D T hD hT
    refine ⟨F,hF,fun i hi => ?_⟩
    have iΩ := uΩ F hF i hi
    obtain_dep ⟨x,ix,cx⟩ := same i (((order F D).mp FD).2.2 i hi)
    obtain_dep ⟨b,ib⟩ := s.total_l I iΩ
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
  obtain_dep ⟨e,id⟩ := ZF.exists_identityBijection Z I Ω
  obtain_dep ⟨s,seed⟩ := nu_seed_rep_l Z (κ := Ω) (A := A) (e := e)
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
  obtain_dep ⟨e,ef,raw⟩ := ZF.exists_setFunctionFromTo_of_denote Z I BinarySchema.identityValue ρ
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
  obtain_dep ⟨s,diag,seed⟩ := cl_ns_id_seed_l CM hw wΩ reg ns pos order gen
  let d : N.Domain := nu_pred_class_l I hU s
  have below (q : N.Domain) : N.mem q d ↔ ∃ x, M.mem x Ω ∧ Nu_pred_image_d I hU x q := by
    obtain ⟨f,rfl⟩ := Quotient.exists_rep q
    refine (seed f).trans ?_
    exact exists_congr fun x => and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ =>
      (cl_ns_rep_eq_l CM hU f c).trans eq_comm
  refine_pack ⟨hU,model,s,diag,below,?_⟩
  intro A sub
  obtain_dep ⟨p,hp⟩ := nu_pred_image_total_l I hU Z A
  obtain_dep ⟨t,inter⟩ := KP.intersection_exists_d (ZF.modelsKP (ZFC.models_zf_l model)) d p
  refine ⟨p,t,hp,inter,fun q => (inter q).trans ⟨?_,?_⟩⟩
  · rintro ⟨qd,qp⟩
    obtain_dep ⟨x,_,hx⟩ := (below q).mp qd
    exact ⟨x,(nu_pred_image_member_l I hU hx hp).mp qp,hx⟩
  · rintro ⟨x,hx,pair⟩
    exact ⟨(below q).mpr ⟨x,sub x hx,pair⟩,(nu_pred_image_member_l I hU pair hp).mpr hx⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CriticalSharpNSSeed
