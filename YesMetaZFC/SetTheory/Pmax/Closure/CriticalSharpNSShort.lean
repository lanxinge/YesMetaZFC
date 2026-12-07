import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNSCompare
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 同一个 NS 原始商中的真实短项模型和规范函数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Ideal LargeCardinal Stationary Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 一次原泛型取商同时回收整个短 EM 层和两个序数。层中的 Ω 是恒等类，层中的 γ
    是原规范函数类。后继函数类保留在同一商中，读作原俱乐部常值像的下一点。 -/
theorem cl_ns_short_read_l {ω Ω x B S κ J Q R : M.Domain} {U : M.Domain → Prop}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (real : Fn0_d ω ω x) (single : ∀ y, M.mem y B ↔ y = x) (tc : Tc_d B S) (meas : Measurable_d I κ)
    (ns : Ns_ideal_d Ω J) (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) :
    ∃ Δ K₀ j θ γ π ℓ η X C,
      Cr_sharp_at_d Z ω B κ Δ K₀ j ∧ M.IsSetBijectionFromTo I π Ω γ ∧
      M.IsOrdinalAddition I ℓ Ω ω ∧ M.SuccessorOf θ Ω ∧ Rd_entry_d θ γ j ∧
      Rd_entry_d Ω Ω j ∧ Rd_entry_d ℓ η j ∧
      Cl_real_short_d CM ω B S ℓ η Δ j ∧ Ja_value_d S η X ∧ M.TransitiveSet X ∧
      M.CardinalLessOrEqual I X Ω ∧ Oc_club_d Ω C ∧
      (∀ a, M.mem a C ↔ M.mem a K₀ ∧ M.mem a Ω) ∧
      ∃ (i : M.mem Ω X) (a : M.mem γ X) (hU : Nu_filter_d Ω U),
        let N := nu_pred_structure_l I hU Z
        ∃ (s f g : Nu_rep_m I Ω) (T c L' : N.Domain),
          N.Models ZFC ∧ N.TransitiveSet T ∧ Nu_pred_image_d I hU C c ∧
          Cl_ind_next_d c (nu_pred_class_l I hU s) (nu_pred_class_l I hU f) ∧
          Cl_ind_next_d L' (nu_pred_class_l I hU s) (nu_pred_class_l I hU g) ∧
          (∀ q, N.mem q (nu_pred_class_l I hU s) → (N.mem q L' ↔ N.mem q c)) ∧
          (∀ i b, Rd_entry_d i b f.graph ↔ M.mem i Ω ∧ Cl_ind_next_d C i b) ∧
          (∀ i b, Rd_entry_d i b g.graph ↔ M.mem i Ω ∧ Cl_otp_d i γ π b) ∧
          Cl_ns_em_pair_d CM hU ω B κ j θ ℓ γ s f ∧
          nu_pred_class_l I hU f = nu_pred_class_l I hU g ∧
          ∃ e : {p // M.mem p X} → {q // N.mem q T},
            Function.Injective e ∧ Function.Surjective e ∧
            (∀ p q, N.mem (e p).val (e q).val ↔ M.mem p.val q.val) ∧
            (e ⟨Ω,i⟩).val = nu_pred_class_l I hU s ∧ (e ⟨γ,a⟩).val = nu_pred_class_l I hU g ∧
            ∃ (L t : M.Domain) (ℓ' t' : N.Domain), M.IsSetBijectionFromTo I t ℓ L ∧ M.IsRestrictionOf I t j ℓ ∧
              N.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)))) t' ℓ' L' ∧
              (∀ q, N.mem q L' ↔ ∃ x : {a // M.mem a X}, M.mem x.val L ∧ q = (e x).val) ∧
              ∀ q r, Rd_entry_d q r t' ↔ ∃ i b : {a // M.mem a X},
                Rd_entry_d i.val b.val t ∧ q = (e i).val ∧ r = (e b).val := by
  obtain_dep ⟨Δ,K₀,j,θ,γ,π,ℓ,η,X₀,_,sharp,jb,normal,club,ΩΩ,succ,θγ,Ωγ,p,sum,ll,θℓ,γη,ℓη,short,ℓΩ,windows,small,initial,⟨C,cC,Cread⟩,_⟩ :=
    cl_real_next_l CM hw (wf.apply ω) hΩ real single tc meas
  have blueprint := short
  obtain_dep ⟨X,L,t,d,R',J',lev,tr,cut,sz,lt,ti,ts,src,bp,ind,nx,modelX⟩ := short
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,
    ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hΩ
  have inf : M.IsInfiniteCardinal I ω Ω := ⟨reg.isCardinal,
    ZF.exists_inclusionInjection Z I (hΩ.1.transitive ω wΩ)⟩
  have oγ := normal.1.1.2 θ (jb.1.1.input_mem_of_pairMember θγ) γ θγ
  have oη := normal.1.1.2 ℓ (jb.1.1.input_mem_of_pairMember ℓη) η ℓη
  have ΩX := ((cut Ω).mp (oη.transitive γ γη Ω Ωγ)).1
  have γX := ((cut γ).mp γη).1
  have xsz := sz Ω inf ℓΩ
  obtain_dep ⟨hU,s,f,g,native,diag,fr,gr,⟨c,ic,next⟩,os,seed,subsets,of,og,H,ht,hr,hm⟩ :=
    cl_ns_raw_functions_l CM hw hΩ reg wΩ cC oγ p ns pos order gen
  have charts : Cl_ns_em_pair_d CM hU ω B κ j θ ℓ γ s f := by
    obtain_dep ⟨d,R₀,e,H₀,_,src,_,smallB,win⟩ := windows
    obtain_dep ⟨V,vv,chart⟩ := win ℓ (jb.1.1.input_mem_of_pairMember ℓη) ll
    obtain_dep ⟨b,P,g,θb,pp,bj,gm⟩ := chart θ θℓ γ θγ
    have raw := cl_ns_em_window_l CM hU hw reg wΩ meas.1.1 (jb.1.1.input_mem_of_pairMember ΩΩ)
      jb normal small Cread diag fr win src smallB ((std_omega_acc_iff_l K hw).mp (wf.apply ω)) sum
      (jb.1.1.input_mem_of_pairMember ℓη) θℓ succ ⟨os,seed⟩ ns pos order gen
    exact_pack ⟨X₀,d,R₀,e,H₀,V,b,P,g,src,θb,vv,pp,bj,gm,raw⟩
  let N := nu_pred_structure_l I hU Z
  let nZ := ZFC.models_zf_l native
  obtain_dep ⟨_,ft,fl,fm⟩ := cl_ns_em_cut_l CM hU ((std_omega_acc_iff_l K hw).mp (wf.apply ω))
    (jb.1.1.input_mem_of_pairMember ℓη) charts
  have eqfg := cl_cut_eq_l nZ.1 wf of.transitive og.transitive fl hr ft
    (fun x hx => (ht x hx).imp fun _ h => h.2) fm hm
  obtain_dep ⟨T,tT,e,ei,eo,em,recover⟩ := cl_ns_transitive_cover_l CM hU subsets tr xsz (InvImage.wf Subtype.val wf)
  have image (a : M.Domain) (ha : M.mem a X) (oa : M.IsOrdinal a) :
      ∀ q, N.mem q (e ⟨a,ha⟩).val ↔ ∃ x, ∃ hx : M.mem x a, q = (e ⟨x,tr a ha x hx⟩).val := by
    intro q
    constructor
    · intro hq
      have qT := tT _ (e ⟨a,ha⟩).property _ hq
      obtain_dep ⟨x,hx⟩ := eo ⟨q,qT⟩
      have h : M.mem x.val a := (em x ⟨a,ha⟩).mp ((congrArg Subtype.val hx).symm ▸ hq)
      exact ⟨x.val,h,(congrArg Subtype.val hx).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact (em ⟨x,tr a ha x hx⟩ ⟨a,ha⟩).mpr hx
  have transImage {a : M.Domain} (ha : M.mem a X) (oa : M.IsOrdinal a) :
      N.TransitiveSet (e ⟨a,ha⟩).val := by
    intro q hq p hp
    obtain ⟨x,hx,rfl⟩ := (image a ha oa q).mp hq
    obtain ⟨y,hy,rfl⟩ := (image x (tr a ha x hx) (oa.mem hx) p).mp hp
    exact (image a ha oa _).mpr ⟨y,oa.transitive x hx y hy,rfl⟩
  have index {a : M.Domain} (ha : M.mem a X) (oa : M.IsOrdinal a) (b : N.Domain)
      (ob : N.IsOrdinal b) (F : M.Domain → N.Domain → Prop)
      (cut : ∀ q, N.mem q b ↔ ∃ x, M.mem x a ∧ F x q) (total : ∀ x, M.mem x a → ∃ q, F x q)
      (mem : ∀ x y q r, F x q → F y r → (N.mem q r ↔ M.mem x y)) : (e ⟨a,ha⟩).val = b := by
    let G (x : M.Domain) (q : N.Domain) := ∃ hx : M.mem x a, q = (e ⟨x,tr a ha x hx⟩).val
    exact cl_cut_eq_l nZ.1 wf (transImage ha oa) ob.transitive (F := G) (G := F)
      (fun q => (image a ha oa q).trans ⟨fun ⟨x,hx,eq⟩ => ⟨x,hx,hx,eq⟩,fun ⟨x,_,hx,eq⟩ => ⟨x,hx,eq⟩⟩)
      cut (fun x hx => ⟨_,hx,rfl⟩) total (by
        rintro x y q r ⟨hx,rfl⟩ ⟨hy,rfl⟩
        exact em ⟨x,tr a ha x hx⟩ ⟨y,tr a ha y hy⟩) mem
  have eqΩ := index ΩX hΩ.1 _ os (Nu_pred_image_d I hU) seed (fun x _ => nu_pred_image_total_l I hU Z x)
    (fun _ _ _ _ h k => nu_pred_image_member_l I hU h k)
  have eqγ := index γX oγ _ og H hr (fun x hx => (ht x hx).imp fun _ h => h.2) hm
  obtain_dep ⟨L',Lread⟩ := recover L
  have inL {i a} (hi : M.mem i ℓ) (ia : Rd_entry_d i a j) : M.mem a L :=
    lt.1.1.output_mem_of_pairMember ((ts.2 i a).mpr ⟨hi,ia⟩)
  have into {a} (ha : M.mem a L) : M.mem a K₀ := by
    obtain_dep ⟨i,_,ia⟩ := lt.2 a ha
    exact jb.1.1.output_mem_of_pairMember ((ts.2 i a).mp ia).2
  have nextL : Cl_ind_next_d L Ω γ := by
    refine ⟨inL θℓ θγ,Ωγ,?_⟩
    intro b bγ bL Ωb
    obtain_dep ⟨i,_,ib⟩ := lt.2 b bL
    have ij := ((ts.2 i b).mp ib).2
    have iκ := jb.1.1.input_mem_of_pairMember ij
    have Ωκ := jb.1.1.input_mem_of_pairMember ΩΩ
    have θκ := jb.1.1.input_mem_of_pairMember θγ
    have oκ := meas.1.1
    have iθ : M.mem i θ := by
      rcases (oκ.mem iκ).trichotomy Z.1 (oκ.mem θκ) (KP.difference_exists_d K) (KP.intersection_exists_d K i θ) with eq | lt | gt
      · have e := Z.1.eq_of_same_members i θ eq
        exact (KP.mem_irrefl_d K γ (jb.1.1.1.2 θ b γ (e ▸ ij) θγ ▸ bγ)).elim
      · exact lt
      · have gb := normal.1.2 θ θκ i iκ gt γ b θγ ij
        exact (KP.mem_irrefl_d K b ((oγ.mem bγ).transitive γ gb b bγ)).elim
    rcases (succ i).mp iθ with li | eq
    · have bΩ := normal.1.2 i iκ Ω Ωκ li b Ω ij ΩΩ
      exact KP.mem_irrefl_d K Ω (hΩ.1.transitive b bΩ Ω Ωb)
    · have q := Z.1.eq_of_same_members i Ω eq
      exact KP.mem_irrefl_d K Ω ((jb.1.1.1.2 Ω b Ω (q ▸ ij) ΩΩ) ▸ Ωb)
  have moved : Cl_ind_next_d L' (nu_pred_class_l I hU s) (nu_pred_class_l I hU g) := by
    rw [← eqΩ,← eqγ]
    refine ⟨(Lread _).mpr ⟨⟨γ,γX⟩,nextL.1,rfl⟩,(em ⟨Ω,ΩX⟩ ⟨γ,γX⟩).mpr nextL.2.1,?_⟩
    intro q qγ qL sq
    obtain ⟨b,bL,rfl⟩ := (Lread q).mp qL
    exact nextL.2.2 b.val ((em b ⟨γ,γX⟩).mp qγ) bL ((em ⟨Ω,ΩX⟩ b).mp sq)
  have trace a (ha : M.mem a Ω) : M.mem a L ↔ M.mem a C := by
    refine ⟨fun h => (Cread a).mpr ⟨into h,ha⟩,fun h => ?_⟩
    have aK := ((Cread a).mp h).1
    obtain_dep ⟨i,iΩ,ia⟩ := (initial a aK).mp ha
    exact inL (ti.1.1.1.transitive θ θℓ i ((succ i).mpr (Or.inl iΩ))) ia
  have fixed {a : M.Domain} (ha : M.mem a Ω) {q : N.Domain} (aq : Nu_pred_image_d I hU a q) :
      (e ⟨a,tr Ω ΩX a ha⟩).val = q := by
    have oq := os.mem ((seed q).mpr ⟨a,ha,aq⟩)
    have slice r : N.mem r q ↔ ∃ b, M.mem b a ∧ Nu_pred_image_d I hU b r := by
      refine ⟨?_,fun ⟨b,hb,br⟩ => (nu_pred_image_member_l I hU br aq).mpr hb⟩
      intro rq
      obtain_dep ⟨b,_,br⟩ := (seed r).mp (os.transitive q ((seed q).mpr ⟨a,ha,aq⟩) r rq)
      exact ⟨b,(nu_pred_image_member_l I hU br aq).mp rq,br⟩
    exact index (tr Ω ΩX a ha) (hΩ.1.mem ha) q oq (Nu_pred_image_d I hU) slice
      (fun b _ => nu_pred_image_total_l I hU Z b) (fun _ _ _ _ h k => nu_pred_image_member_l I hU h k)
  have compare q (hq : N.mem q (nu_pred_class_l I hU s)) : N.mem q L' ↔ N.mem q c := by
    obtain_dep ⟨a,ha,aq⟩ := (seed q).mp hq
    refine ((Lread q).trans ?_).trans ((trace a ha).trans (nu_pred_image_member_l I hU aq ic).symm)
    refine ⟨?_,fun h => ⟨⟨a,tr Ω ΩX a ha⟩,h,(fixed ha aq).symm⟩⟩
    rintro ⟨b,hb,bq⟩
    have eab : (⟨a,tr Ω ΩX a ha⟩ : {x // M.mem x X}) = b :=
      ei (Subtype.ext ((fixed ha aq).trans bq))
    have h : b.val = a := (congrArg Subtype.val eab).symm
    exact h ▸ hb
  have oκ := meas.1.1
  have ℓκ := jb.1.1.input_mem_of_pairMember ℓη
  have ηκ := jb.1.1.output_mem_of_pairMember ℓη
  have ℓX : M.MemberSubset ℓ X := by
    have lower := nm_no_drop_l I Z oκ jb.1.1 (fun i j x y ij ix jy => normal.1.2 i
      (jb.1.1.input_mem_of_pairMember ix) j (jb.1.1.input_mem_of_pairMember jy) ij x y ix jy) ℓ η ℓη
    have le : M.MemberSubset ℓ η := by
      rcases (oκ.mem ℓκ).trichotomy Z.1 oη (KP.difference_exists_d K) (KP.intersection_exists_d K ℓ η) with eq | lt | gt
      · exact fun x hx => (eq x).mp hx
      · exact oη.transitive ℓ lt
      · exact (lower gt).elim
    exact fun x hx => ((cut x).mp (le x hx)).1
  have entries {i b : M.Domain} (ib : Rd_entry_d i b t) : M.mem i X ∧ M.mem b X := by
    obtain_dep ⟨hi,ij⟩ := (ts.2 i b).mp ib
    exact ⟨ℓX i hi,((cut b).mp (normal.1.2 i (jb.1.1.input_mem_of_pairMember ij) ℓ ℓκ hi b η ij ℓη)).1⟩
  let nT : Nonempty {a // N.mem a T} := ⟨e ⟨Ω,ΩX⟩⟩
  let kx := ZF.modelsKP (ZFC.models_zf_l modelX)
  have pairX (i b : {a // M.mem a X}) : ∃ p : {a // M.mem a X}, KPair_d M p.val i.val b.val := by
    obtain_dep ⟨p,hp⟩ := (kp_pair_l kx).total i b
    let ρ : Env (rt_model_l X nx) 3 := ⟨Fin.cases p (Fin.cases i fun _ => b),fun _ => p⟩
    have read := (rt_model_delta_l tr nx (kpair0_delta_l (.newest : Term 3) (.bound 1) (.bound 2)) ρ).trans
      (kpair0_sat_l Z.1 _ .newest (.bound 1) (.bound 2))
    exact ⟨p,read.mp ((kpair0_sat_l kx.1 ρ .newest (.bound 1) (.bound 2)).mpr hp)⟩
  have pairMove (p i b : {a // M.mem a X}) : KPair_d M p.val i.val b.val ↔
      KPair_d N (e p).val (e i).val (e b).val := by
    let ρ : Env (rt_model_l X nx) 3 := ⟨Fin.cases p (Fin.cases i fun _ => b),fun _ => p⟩
    let σ : Env (rt_model_l T nT) 3 := ⟨fun k => e (ρ.bound k),fun _ => e p⟩
    let φ : Formula 1 3 := kpair0_m .newest (.bound 1) (.bound 2)
    have delta := kpair0_delta_l (.newest : Term 3) (.bound 1) (.bound 2)
    have dl := (rt_model_delta_l tr nx (φ := φ) delta ρ).trans (kpair0_sat_l Z.1 _ .newest (.bound 1) (.bound 2))
    have dr := (rt_model_delta_l tT nT (φ := φ) delta σ).trans (kpair0_sat_l nZ.1 _ .newest (.bound 1) (.bound 2))
    exact dl.symm.trans ((pc_formula_l (M := rt_model_l X nx) (N := rt_model_l T nT)
      (fun x y => e x = y) (fun p => ⟨e p,rfl⟩) eo
      (fun {_ _ _ _} h g => h ▸ g ▸ (em _ _).symm) φ (kpair0_m_freeClosed _ _ _ rfl rfl rfl) ρ σ
      (fun _ => rfl)).trans dr)
  obtain_dep ⟨t',tread⟩ := recover t
  have actual q r : Rd_entry_d q r t' ↔ ∃ i b : {a // M.mem a X},
      Rd_entry_d i.val b.val t ∧ q = (e i).val ∧ r = (e b).val := by
    constructor
    · rintro ⟨p,pair,pt⟩
      obtain ⟨i,hi,rfl⟩ := (tread p).mp pt
      obtain_dep ⟨a,b,ab⟩ := lt.1.1.1.1 i.val hi
      have abt : Rd_entry_d a b t := ⟨i.val,ab,hi⟩
      let j : {a // M.mem a X} := ⟨a,(entries abt).1⟩
      let k : {a // M.mem a X} := ⟨b,(entries abt).2⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l N pair ((pairMove i j k).mp ab)
      exact ⟨j,k,abt,rfl,rfl⟩
    · rintro ⟨i,b,⟨p,pair,pt⟩,rfl,rfl⟩
      obtain_dep ⟨q,hq⟩ := pairX i b
      have eq := kpair_unique_l M Z.1 hq pair
      exact ⟨(e q).val,(pairMove q i b).mp hq,(tread _).mpr ⟨q,eq.symm ▸ pt,rfl⟩⟩
  obtain ⟨ℓ',ℓread⟩ := recover ℓ
  have tj : N.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP nZ)) t' ℓ' L' := by
    refine ⟨⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩,?_⟩
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := (tread q).mp hq
      obtain_dep ⟨i,b,ib⟩ := lt.1.1.1.1 p.val hp
      have both := entries (show Rd_entry_d i b t from ⟨p.val,ib,hp⟩)
      exact ⟨_,_,(pairMove p ⟨i,both.1⟩ ⟨b,both.2⟩).mp ib⟩
    · intro q r v qr qv
      obtain_dep ⟨i,b,ib,qi,rb⟩ := (actual q r).mp qr
      obtain_dep ⟨j,k,jk,qj,vk⟩ := (actual q v).mp qv
      have eij := ei (Subtype.ext (qi.symm.trans qj))
      have ebk := lt.1.1.1.2 i.val b.val k.val ib ((congrArg Subtype.val eij).symm ▸ jk)
      exact rb.trans ((congrArg (fun x => (e x).val) (Subtype.ext ebk)).trans vk.symm)
    · intro q
      refine ⟨?_,?_⟩
      · intro hq
        obtain ⟨i,hi,rfl⟩ := (ℓread q).mp hq
        obtain_dep ⟨b,_,ib⟩ := lt.1.1.2.2 i.val hi
        exact ⟨_,(actual _ _).mpr ⟨i,⟨b,(entries ib).2⟩,ib,rfl,rfl⟩⟩
      · rintro ⟨r,qr⟩
        obtain_dep ⟨i,_,ir,iq,_⟩ := (actual q r).mp qr
        exact (ℓread q).mpr ⟨i,lt.1.1.input_mem_of_pairMember ir,iq⟩
    · intro q hq
      obtain ⟨i,hi,rfl⟩ := (ℓread q).mp hq
      obtain_dep ⟨b,hb,ib⟩ := lt.1.1.2.2 i.val hi
      let p : {a // M.mem a X} := ⟨b,(entries ib).2⟩
      exact ⟨(e p).val,(Lread _).mpr ⟨p,hb,rfl⟩,(actual _ _).mpr ⟨i,p,ib,rfl,rfl⟩⟩
    · intro q r v qv rv
      obtain_dep ⟨i,b,ib,qi,vb⟩ := (actual q v).mp qv
      obtain_dep ⟨j,k,jk,rj,vk⟩ := (actual r v).mp rv
      have ebk := ei (Subtype.ext (vb.symm.trans vk))
      have eij := lt.1.2 i.val j.val b.val ib ((congrArg Subtype.val ebk).symm ▸ jk)
      exact qi.trans ((congrArg (fun x => (e x).val) (Subtype.ext eij)).trans rj.symm)
    · intro r hr
      obtain ⟨b,hb,rfl⟩ := (Lread r).mp hr
      obtain_dep ⟨i,hi,ib⟩ := lt.2 b.val hb
      let p : {a // M.mem a X} := ⟨i,(entries ib).1⟩
      exact ⟨(e p).val,(ℓread _).mpr ⟨p,hi,rfl⟩,(actual _ _).mpr ⟨p,b,ib,rfl,rfl⟩⟩
  exact_pack ⟨Δ,K₀,j,θ,γ,π,ℓ,η,X,C,sharp,p,sum,succ,θγ,ΩΩ,ℓη,blueprint,lev,tr,xsz,cC,Cread,
    ΩX,γX,hU,s,f,g,T,c,L',native,tT,ic,next,moved,compare,fr,gr,charts,eqfg,e,ei,eo,em,eqΩ,eqγ,L,t,ℓ',t',lt,ts,tj,Lread,actual⟩

end YesMetaZFC.SetTheory.Pmax
