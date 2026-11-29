import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedHistory

/-! # 同一末映射同时对齐 NS 并比较两个集合像 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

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
  obtain ⟨x,Bₛ,S,Δ,j,C,γ,π,D,E₀,f,g,L,W,U,_,_,_,oγ,πb,club,dc,e1,_,fb,gb,fg,pair,apart,dC,eC,points,
    prod,pow,uf,stat,dis⟩ := cl_root_paired_schedule_l CM wf hw hΩ zero meas ns root size iter
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,
    ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hΩ
  have earlier i j (ji : Rd_entry_d j i g) : M.mem i j := ((pair i j).mp ((fg i j).mpr ji)).2.2.1
  obtain ⟨η,F,T,Q,G,H,E,hη,_,hist,_,bit⟩ := cl_paired_history_l CM hw hΩ zero root size iter aX bX b₁X bp b₁p bdis
    gb.1.1 earlier apart (fun i α ia => (stat i α ia).2) dis (fun a ha => points a (eC a ha))
  have full := hist
  obtain ⟨diag,lin,zc,stages,_,_,hf,steps,limits,sched⟩ := hist
  have stage i (hi : M.mem i η) : ∃ d Y R', Rd_entry_d i d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y R' := by
    obtain ⟨d,Y,R',id,tr,src,_⟩ := stages i hi
    exact ⟨d,Y,R',id,tr,src⟩
  let hist₀ : Co_trans_history_d Z ω z c κ J η T Q G H := ⟨diag,lin,zc,stage,steps,limits,hf⟩
  have read i d Y R' (iΩ : M.mem i Ω) (id : Rd_entry_d i d Q) (src : Smem_d I d Y R') :=
    co_enum_read_l Z ((co_stage_read_l Z diag stages ((diag.model_domain i).mpr ⟨d,id⟩) id src).2 iΩ)
  obtain ⟨d,Y,R',r,J',C₀,Ωd,tr,src,zr,kΩ,jJ,_,nsTrace⟩ := co_history_terminal_ns_l Z hw wΩ hΩ reg
    hη.predecessor_mem ns diag lin zero zc root.model root.transitive root.kappa_mem root.limit.1 root.ideal_mem root.ideal
    stage (fun i d Y R' hi id src => (read i d Y R' hi id src).1) (fun i d Y R' hi id src => (read i d Y R' hi id src).2)
    steps limits sched prod (fn0_function_l K uf).2.1 (fun i a ia => (stat i a ia).1)
  have endMap := diag.elementary z Ω r c X R d Y R' zr zc Ωd root.model.1 src.1
  obtain ⟨A',_,aA⟩ := endMap.1.1.2.2 A aX
  obtain ⟨B',_,bB⟩ := endMap.1.1.2.2 B bX
  have aΩ := (endMap.subset_l Z hw root.transitive tr root.model src aA kΩ).mp sa
  have bΩ := (endMap.subset_l Z hw root.transitive tr root.model src bB kΩ).mp bp.1
  have successorBelow {a b : M.Domain} (ha : M.mem a Ω) (sab : M.SuccessorOf b a) : M.mem b Ω := by
    obtain ⟨e,eΩ,ae⟩ := reg.isLimitOrdinal.2.2 a ha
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
    obtain ⟨p',zp',ki⟩ := (points i iC).2.2.1 hist₀ iη
    have kp : Rd_entry_d κ i p := diag.map_unique_l Z zp' zp ▸ ki
    obtain ⟨e,M₀,R₀,ie,tr₀,src₀⟩ := stage i iη
    have map := diag.elementary z i p c X R e M₀ R₀ zp zc ie root.model.1 src₀.1
    obtain ⟨W,_,pW⟩ := map.1.1.2.2 P root.power_mem
    have ak := map.member_l I Z hw root.model src₀ Va pW
    have av := ak.mp ((root.power V).mpr ⟨vX,sub⟩)
    obtain ⟨q,iq⟩ := diag.map_l Z (lin i Ω hη.predecessor_mem iΩ)
    have m₀ := diag.elementary i Ω q e M₀ R₀ d Y R' iq ie Ωd src₀.1 src.1
    obtain ⟨y,_,ay⟩ := m₀.1.1.2.2 a (map.1.1.output_mem_of_pairMember Va)
    have eq := endMap.1.1.1.2 V y V' (diag.comp z i Ω p q r zp iq zr V a y Va ay) vV
    obtain ⟨U',kU',_,seed⟩ := co_history_terminal_filter_l Z hw diag lin zero zc root stage steps limits
      i k Ω p q i W sk zp iq (lin i k kη sk.predecessor_mem) (lin k Ω hη.predecessor_mem kΩ) kp pW
    have eqU := steps.1.2 k U' U kU' kU
    exact eq ▸ eqU ▸ seed a y av ay
  have e2 a b (ab : Rd_entry_d a b f) : M.mem a A' ↔ M.mem b B' := by
    have bC := ((pair a b).mp ab).2.1
    have aC := dC a (fb.1.1.input_mem_of_pairMember ab)
    obtain ⟨k,_,sk⟩ := KP.ordinal_successor_l K (hΩ.1.mem (club.1.1 b bC))
    obtain ⟨U,kU,mark⟩ := bit k b (successorBelow (club.1.1 b bC) sk) sk
    obtain ⟨l,p,q,V,u,v,sl,zp,zq,Au,Bv,lV,decide⟩ := mark a ((fg a b).mp ab)
    exact (memberAt aC sl lV zp Au aA aX sa).trans (decide.trans (memberAt bC sk kU zq Bv bB bX bp.1).symm)
  obtain ⟨D₁,d₁,agree⟩ := e1
  obtain ⟨D',dc',read'⟩ := oc_inter_club_l I Z hw wΩ reg dc d₁
  refine ⟨γ,π,D,D',E₀,f,η,T,Q,G,H,E,U,d,Y,R',r,J',A',B',oγ,πb,dc,dc',fun i hi => ((read' i).mp hi).1,
    fb,hη,full,Ωd,tr,src,zr,kΩ,jJ,aA,bB,aΩ,bΩ,nsTrace,e2,?_⟩
  intro i hi
  obtain ⟨id,id₁⟩ := (read' i).mp hi
  obtain ⟨a,ia,ot⟩ := agree i id₁
  exact ⟨a,ot,e2 i a ((pair i a).mpr ⟨id,ia⟩)⟩

end YesMetaZFC.SetTheory.Pmax
