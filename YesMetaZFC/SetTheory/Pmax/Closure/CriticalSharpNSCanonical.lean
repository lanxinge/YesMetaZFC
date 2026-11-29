import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalCut
import YesMetaZFC.SetTheory.Ideal.QuotientOrder

/-! # 原 NS 泛型商中的规范序型截口 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 原代表在一个实际泛型成员上逐点同值。 -/
def Cl_ns_eq_d (U : M.Domain → Prop) (f g : M.Domain) : Prop :=
  ∃ A, U A ∧ ∀ i, M.mem i A → ∃ a, Rd_entry_d i a f ∧ Rd_entry_d i a g

/-- 序数代表的严格成员比较在原泛型成员上读取。 -/
def Cl_ns_lt_d (U : M.Domain → Prop) (f g : M.Domain) : Prop :=
  ∃ A, U A ∧ ∀ i, M.mem i A → ∃ a b, Rd_entry_d i a f ∧ Rd_entry_d i b g ∧ M.mem a b

/-- 原 NS 泛型包含每一个实在的地面俱乐部。 -/
theorem cl_ns_club_l (kp : M.Models KP) {Ω J Q R C : M.Domain} {U : M.Domain → Prop}
    (id : Id_ideal_d Ω J) (ns : Ns_ideal_d Ω J) (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) (club : Oc_club_d Ω C) : U C := by
  obtain ⟨B,comp⟩ := KP.difference_exists_d kp C Ω
  have bJ := (ns B).mpr ⟨fun i hi => ((comp i).mp hi).1,C,club,fun i hi => ((comp i).mp hi).2⟩
  exact (id_generic_decides_l kp id pos order gen club.1.1 comp).mpr
    (fun bu => ((pos B).mp (gen.proper B bu).1).2 bJ)

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 规范函数及每一取值的实际序型图。Hartogs 性只用于确认取值可数。 -/
theorem cl_ns_canonical_graph_l {ω Ω γ π : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (oγ : M.IsOrdinal γ) (pf : M.IsSetFunction I π) :
    ∃ f, Fn0_d Ω Ω f ∧ ∀ i a, Rd_entry_d i a f ↔ M.mem i Ω ∧ Cl_otp_d i γ π a := by
  obtain ⟨f,fn,read⟩ := cl_canonical_exists_l K (ZF.separates_l Z) (κ := Ω) (p := π) oγ
  refine ⟨f,fn0_of_function_l K ⟨fn,?_,?_⟩,read⟩
  · intro i
    exact ⟨fun hi => by
      obtain ⟨A,R,a,F,q⟩ := cl_slice_exists_l K (ZF.separates_l Z) (i := i) (p := π) oγ
      exact ⟨a,(read i a).mpr ⟨hi,A,R,F,q⟩⟩,fun ⟨a,ia⟩ => ((read i a).mp ia).1⟩
  · intro i hi
    obtain ⟨A,R,a,F,q⟩ := cl_slice_exists_l K (ZF.separates_l Z) (i := i) (p := π) oγ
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
    obtain ⟨D,hD,dA,dB⟩ := gen.directed A B hA hB
    obtain ⟨i,hi,_⟩ := ((ns_pos_iff_stationary_l ns D).mp ((pos D).mp (gen.proper D hD).1)).2
      Ω (oc_self_club_l reg.isLimitOrdinal)
    exact ⟨i,((order D A).mp dA).2.2 i hi,((order D B).mp dB).2.2 i hi⟩
  have tail n (hn : M.mem n Ω) : ∃ T, U T ∧ ∀ i, M.mem i T → M.mem n i := by
    obtain ⟨T,club,read⟩ := oc_tail_club_l K reg.isLimitOrdinal hn
    exact ⟨T,cl_ns_club_l K id ns pos order gen club,fun i hi => ((read i).mp hi).2⟩
  have forward {β δ f h} (od : M.IsOrdinal δ) (dγ : δ = γ ∨ M.mem δ γ) (bd : M.mem β δ)
      (ff : Fn0_d Ω Ω f) (hf : Fn0_d Ω Ω h) (cf : Cl_canonical_d β π f) (ch : Cl_canonical_d δ π h) :
      Cl_ns_lt_d U f h := by
    have bγ : M.mem β γ := dγ.elim (fun he => he ▸ bd) (fun hd => oγ.transitive δ hd β bd)
    obtain ⟨n,nΩ,np⟩ := p.2 β bγ
    obtain ⟨T,hT,tr⟩ := tail n nΩ
    refine ⟨T,hT,fun i hi => ?_⟩
    have iΩ := ub T hT i hi
    obtain ⟨a,_,ia⟩ := ff.2.1 i iΩ
    obtain ⟨b,_,ib⟩ := hf.2.1 i iΩ
    obtain ⟨A,R,F,q⟩ := cf i a ia
    obtain ⟨D,S,G,r⟩ := ch i b ib
    obtain ⟨v,hv,bv⟩ := r.2.2.2.function.2.1 β (r.carrier_l.mpr ⟨bd,n,tr i hi,np⟩)
    exact ⟨a,b,ia,ib,(cl_slice_point_l K sep od q r bv).symm ▸ hv⟩
  obtain ⟨g,gf,gs⟩ := cl_ns_canonical_graph_l CM hw hΩ oγ p.1.1.1
  have cg : Cl_canonical_d γ π g := fun i a ia => ((gs i a).mp ia).2
  refine ⟨g,gf,cg,?_,?_⟩
  · intro β δ f h ob od dγ bγ ff hf cf ch
    refine ⟨?_,fun bd => forward od dγ bd ff hf cf ch⟩
    rintro ⟨A,hA,lt⟩
    rcases ob.trichotomy Z.1 od (KP.difference_exists_d K) (KP.intersection_exists_d K β δ) with eq | bd | db
    · have e := Z.1.eq_of_same_members β δ eq
      obtain ⟨i,hi,_⟩ := meet A A hA hA
      obtain ⟨a,b,ia,ib,ab⟩ := lt i hi
      obtain ⟨D,S,F,q⟩ := cf i a ia
      obtain ⟨E,T,G,r⟩ := ch i b ib
      exact (KP.mem_irrefl_d K b (cl_slice_unique_l K sep (e ▸ q) r ▸ ab)).elim
    · exact bd
    · obtain ⟨B,hB,gt⟩ := forward ob bγ db hf ff ch cf
      obtain ⟨i,ia,ib⟩ := meet A B hA hB
      obtain ⟨x,y,ix,iy,xy⟩ := lt i ia
      obtain ⟨y',x',iy',ix',yx⟩ := gt i ib
      have ex := (fn0_function_l K ff).1.2 i x' x ix' ix
      have ey := (fn0_function_l K hf).1.2 i y' y iy' iy
      have oy := hΩ.1.mem (hf.bound_l iy).2
      exact (KP.mem_irrefl_d K y (oy.transitive x xy y (ey ▸ ex ▸ yx))).elim
  · intro h hf lt
    obtain ⟨A,hA,read⟩ := lt
    obtain ⟨r,rf,regress,witness⟩ := cl_regressive_exists_l K sep hΩ.1 oγ (ub A hA) p.1.1.1
      (fn0_function_l K hf).1 (fun i hi => by
        obtain ⟨a,b,ia,ib,ab⟩ := read i hi
        exact ⟨a,b,ia,cg i b ib,ab⟩)
    obtain ⟨n,B,nΩ,hB,_,fiber⟩ := id_generic_normal_kp_l K normal pos order gen hA rf
      (fun _ _ _ h => regress _ _ h)
    obtain ⟨β,bγ,nβ⟩ := p.1.1.2.2 n nΩ
    obtain ⟨f,ff,fs⟩ := cl_ns_canonical_graph_l CM hw hΩ (oγ.mem bγ) p.1.1.1
    refine ⟨β,f,bγ,ff,(fun i a ia => ((fs i a).mp ia).2),B,hB,fun i hi => ?_⟩
    obtain ⟨a,_,ia⟩ := hf.2.1 i (ub B hB i hi)
    obtain ⟨D,S,t,G,u,ba⟩ := witness i n a β (fiber i hi) ia nβ
    obtain ⟨b,_,ib⟩ := ff.2.1 i (ub B hB i hi)
    obtain ⟨E,T,F,q⟩ := ((fs i b).mp ib).2
    exact ⟨a,ia,cl_slice_point_l K sep oγ q u ba ▸ ib⟩

end YesMetaZFC.SetTheory.Pmax
