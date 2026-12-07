import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalCut
import YesMetaZFC.SetTheory.Pmax.Closure.ClubMeasure
import YesMetaZFC.SetTheory.Pmax.Closure.CommonUltrafilter

/-! # 从完整旧历史到共同商的临界初段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable (hKP : M.Models KP) in
private set_predicate Cl_ord_height_d / cl_ord_height_m (D θ) in M using hKP :=
  ⟪θ ⊆ D ∧ ∀ x ∈ D, x ∈ θ ↔ KP.ord0_sat_l(x)⟫

private theorem cl_ord_height_delta_l {n} (D θ : Term n) : (cl_ord_height_m D θ).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (KP.ord0_delta_l ..)))

include Z in
/-- 逐行序数高度一次收集，值域恰由原行表确定。 -/
private theorem cl_row_heights_l (F : M.Domain) :
    ∃ H, ∀ θ, M.mem θ H ↔ ∃ i D, Rd_entry_d i D F ∧
      ∀ x, M.mem x θ ↔ M.mem x D ∧ M.IsOrdinal x := by
  obtain_dep ⟨R,range⟩ := rd_fun_exists_l K .range F F F
  let φ : Delta0BinarySchema 0 := {code := closedₛ cl_ord_height_m (.bound 1) .newest,delta0 := deltaₛ cl_ord_height_delta_l ..}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => F⟩
  let ψ := S1_binary.of_delta0 φ
  have sat D θ : ψ.schema.denote ρ D θ ↔ ∀ x, M.mem x θ ↔ M.mem x D ∧ M.IsOrdinal x := by
    apply (S1_binary.of_delta0_sat_l φ ρ D θ).trans
    apply (BinarySchema.read_open _ _ ρ D θ).trans
    refine (cl_ord_height_sat_l K ..).trans ?_
    exact ⟨fun h x => ⟨fun hx => ⟨h.1 x hx,(h.2 x (h.1 x hx)).mp hx⟩,
      fun ⟨xd,ox⟩ => (h.2 x xd).mpr ox⟩,
      fun h => ⟨fun x hx => ((h x).mp hx).1,fun x xd => (h x).trans (and_iff_right xd)⟩⟩
  obtain ⟨H,hH⟩ := KP.s1_image_l K ψ ρ R (fun D _ => by
    let χ : Delta0UnarySchema 0 := {code := closedₛ KP.ord0_m .newest,delta0 := deltaₛ KP.ord0_delta_l _}
    obtain ⟨θ,cut⟩ := KP.separation_exists_d K χ ρ D
    exact ⟨θ,(sat D θ).mpr fun x => (cut x).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l K ..)⟩)
    (fun D _ s t hs ht => Z.1.eq_of_same_members s t
      (fun x => ((sat D s).mp hs x).trans ((sat D t).mp ht x).symm))
  refine ⟨H,fun θ => (hH θ).trans ⟨?_,?_⟩⟩
  · rintro ⟨D,dR,ht⟩
    obtain_dep ⟨i,iD⟩ := (range D).mp dR
    exact ⟨i,D,iD,(sat D θ).mp ht⟩
  · rintro ⟨i,D,iD,ht⟩
    exact ⟨D,(range D).mpr ⟨i,iD⟩,(sat D θ).mpr ht⟩

/-- 每份原历史给出的规范函数及其在工作行中的实际支配见证。 -/
noncomputable def Cl_chain_cuts_d (κ F : M.Domain) : Prop :=
  ∀ i D, Rd_entry_d i D F →
    ∃ j E θ p g, Rd_entry_d j E F ∧
      (∀ x, M.mem x θ ↔ M.mem x D ∧ M.IsOrdinal x) ∧ Cl_canonical_cut_d Z E κ θ p g ∧
      ∀ h, M.mem h D → Fn0_d κ κ h → ∃ C, M.mem C E ∧ Oc_club_d κ C ∧
        ∀ ξ, M.mem ξ C → ∃ v w, Rd_entry_d ξ v h ∧ Rd_entry_d ξ w g ∧ M.mem v w

/-- 给定原行表，以及从各份已存原历史得到的规范函数和支配 club，
    直接构造共同原商中 κ 常值类以下的传递塌缩。序型是原行高度的精确上确界。 -/
theorem cl_critical_initial_chain_l {α F X κ U : M.Domain}
    (oa : M.IsOrdinal α) (ne : ∃ i, M.mem i α) (fn : M.IsSetFunction I F) (dom : M.IsDomainOf I α F)
    (union : ∀ x, M.mem x X ↔ ∃ i, M.mem i α ∧ ∃ D, Rd_entry_d i D F ∧ M.mem x D)
    (nested : ∀ i j D E, M.mem i j → Rd_entry_d i D F → Rd_entry_d j E F → M.MemberSubset D E)
    (model : ∀ i D, Rd_entry_d i D F → ∃ c R, M.TransitiveSet D ∧ ∃ src : Smem_d I c D R,
      ∃ _KD : (smdl_structure_l I (R := R) src.1.2.1).Models KP,
      let L := smdl_structure_l I (R := R) src.1.2.1
      Sep_schema_d L ∧ ∃ k J : L.Domain, k.val = κ ∧ L.IsLimitOrdinal k ∧ Id_base_d k J ∧
        Id_bounded_d k J ∧ Id_normal_d k J ∧ ∀ A, M.mem A J.val → ¬ M.mem A U)
    (cuts : Cl_chain_cuts_d Z κ F)
    (ultra : Sf_ultra_d X κ U) (inSource : M.MemberSubset U X) (normal : Cl_normal_d X κ U) :
    ∃ W R G c P C T h b D Θ J,
      (∀ θ, M.mem θ W ↔ ∃ i E, Rd_entry_d i E F ∧ ∀ x, M.mem x θ ↔ M.mem x E ∧ M.IsOrdinal x) ∧
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f) ∧
      Rp_model_d I κ X U R c G P C T ∧ Rd_entry_d h b P ∧
      (∀ i y, Rd_entry_d i y h ↔ M.mem i κ ∧ y = κ) ∧
      (∀ x, M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T) ∧
      M.IsUnionOf Θ W ∧ M.IsOrdinal Θ ∧ Wc_iso_d D T Θ J := by
  have sub {i E} (iE : Rd_entry_d i E F) : M.MemberSubset E X :=
    fun x xE => (union x).mpr ⟨i,(dom i).mpr ⟨E,iE⟩,E,iE,xE⟩
  have cover := cl_kp_cover_chain_l Z oa ne fn dom union nested (fun i E iE => by
    obtain_dep ⟨c,R,tr,src,k,sep,_⟩ := model i E iE
    exact_pack ⟨c,R,tr,src,k,sep⟩)
  have large {i E C} (iE : Rd_entry_d i E F) (cE : M.mem C E) (club : Oc_club_d κ C) : M.mem C U := by
    obtain_dep ⟨c,R,tr,src,KD,_,k,J,eq,lim,base,bounded,norm,avoid⟩ := model i E iE
    have u : Sf_ultra_d X k.val U := eq.symm ▸ ultra
    exact cl_ultra_row_club_l Z src tr KD lim base bounded norm (sub iE) u avoid cE (eq.symm ▸ club)
  obtain ⟨i,iα⟩ := ne
  obtain_dep ⟨E,iE⟩ := (dom i).mp iα
  obtain_dep ⟨c,R,tr,src,KD,_,k,J,eq,lim,base,bounded,norm,avoid⟩ := model i E iE
  let L := smdl_structure_l I (R := R) src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have mem (a b : L.Domain) := smem_member_l I src.1 src.2 a b
  have kX := sub iE κ (eq ▸ k.property)
  have ol := (cl_inside_ordinal_l Z src tr KD k).mp lim.1
  have oκ : M.IsOrdinal κ := eq ▸ ol
  obtain_dep ⟨z,zk⟩ := lim.2.1
  have tail n (nk : M.mem n κ) : ∃ C, M.mem C U ∧ ∀ ξ, M.mem ξ C → M.mem n ξ := by
    have nk' : M.mem n k.val := eq.symm ▸ nk
    let n₀ : L.Domain := ⟨n,tr k.val k.property n nk'⟩
    obtain_dep ⟨C,cClub,read⟩ := oc_tail_club_l KD lim ((mem n₀ k).mpr nk')
    have out := (oc_club_transfer_l e ei full k C).mpr cClub
    refine ⟨C.val,large iE C.property (eq ▸ out),fun ξ h => ?_⟩
    let ξ₀ : L.Domain := ⟨ξ,tr C.val C.property ξ h⟩
    exact (mem n₀ ξ₀).mp (((read ξ₀).mp ((mem ξ₀ C).mpr h)).2)
  obtain_dep ⟨W,heights⟩ := cl_row_heights_l Z F
  have each θ (hθ : M.mem θ W) : ∃ p g, Cl_canonical_cut_d Z X κ θ p g := by
    obtain_dep ⟨i,D,iD,ht⟩ := (heights θ).mp hθ
    obtain_dep ⟨j,E,t,p,g,jE,r,cut,_⟩ := cuts i D iD
    have eq := Z.1.eq_of_same_members t θ (fun x => (r x).trans (ht x).symm)
    exact ⟨p,g,eq ▸ cut.mono_l Z (sub jE)⟩
  have cofinal h (hX : M.mem h X) (hf : Fn0_d κ κ h) :
      ∃ θ p g, M.mem θ W ∧ Cl_canonical_cut_d Z X κ θ p g ∧ Cl_dominates_d U h g := by
    obtain_dep ⟨i,_,D,iD,hD⟩ := (union h).mp hX
    obtain_dep ⟨j,E,θ,p,g,jE,ht,cut,dom⟩ := cuts i D iD
    obtain_dep ⟨C,cE,cClub,lt⟩ := dom h hD hf
    exact_pack ⟨θ,p,g,(heights θ).mpr ⟨i,D,iD,ht⟩,cut.mono_l Z (sub jE),C,large jE cE cClub,lt⟩
  obtain_dep ⟨R,G,c,P,C,T,h,b,D,Θ,J,rel,pool,mp,hb,hc,below,sup,oΘ,iso⟩ :=
    cl_critical_initial_l Z cover ultra inSource normal tail oκ kX ⟨z.val,eq ▸ (mem z k).mp zk⟩ each cofinal
  exact_pack ⟨W,R,G,c,P,C,T,h,b,D,Θ,J,heights,rel,pool,mp,hb,hc,below,sup,oΘ,iso⟩

/-- 指定一行的正集后直接构造共同正规超滤子，并得到该原商的整个临界初段。 -/
theorem cl_critical_initial_seed_chain_l {ω α F H X κ p : M.Domain}
    (hw : M.IsOmega ω) (count : M.CardinalLessOrEqual I X ω)
    (oa : M.IsOrdinal α) (fn : M.IsSetFunction I F) (dom : M.IsDomainOf I α F)
    (ig : M.IsSetFunction I H) (gd : M.IsDomainOf I α H)
    (union : ∀ x, M.mem x X ↔ ∃ i, M.mem i α ∧ ∃ D, Rd_entry_d i D F ∧ M.mem x D)
    (nested : ∀ i j D E, M.mem i j → Rd_entry_d i D F → Rd_entry_d j E F → M.MemberSubset D E)
    (model : ∀ i D J, Rd_entry_d i D F → Rd_entry_d i J H →
      ∃ c R, M.TransitiveSet D ∧ ∃ src : Smem_d I c D R,
        ∃ _KD : (smdl_structure_l I (R := R) src.1.2.1).Models KP,
        let L := smdl_structure_l I (R := R) src.1.2.1
        Sep_schema_d L ∧ ∃ k j : L.Domain, k.val = κ ∧ j.val = J ∧ L.IsLimitOrdinal k ∧
          Id_ideal_d k j ∧ Id_bounded_d k j ∧ Id_normal_d k j)
    (compatible : ∀ i j D J L, M.mem i j → Rd_entry_d i D F → Rd_entry_d i J H → Rd_entry_d j L H →
      ∀ A, M.mem A D → (M.mem A J ↔ M.mem A L))
    (cuts : Cl_chain_cuts_d Z κ F)
    {i D J : M.Domain} (iD : Rd_entry_d i D F) (iJ : Rd_entry_d i J H)
    (pD : M.mem p D) (pos : Id_pos_d κ J p) :
    ∃ U W R G c P C T h b B Θ e,
      M.mem p U ∧ M.MemberSubset U X ∧ Sf_ultra_d X κ U ∧ Cl_normal_d X κ U ∧
      (∀ j V A, Rd_entry_d j V H → M.mem A V → ¬ M.mem A U) ∧
      (∀ θ, M.mem θ W ↔ ∃ j E, Rd_entry_d j E F ∧ ∀ x, M.mem x θ ↔ M.mem x E ∧ M.IsOrdinal x) ∧
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f) ∧
      Rp_model_d I κ X U R c G P C T ∧ Rd_entry_d h b P ∧
      (∀ n y, Rd_entry_d n y h ↔ M.mem n κ ∧ y = κ) ∧
      (∀ x, M.mem x B ↔ M.mem x C ∧ Rd_entry_d x b T) ∧
      M.IsUnionOf Θ W ∧ M.IsOrdinal Θ ∧ Wc_iso_d B T Θ e := by
  have ideals j E V (jE : Rd_entry_d j E F) (jV : Rd_entry_d j V H) : Cl_ideal_row_d (ZF.modelsKP Z) κ E V := by
    obtain_dep ⟨c,R,tr,src,KD,_,k,v,eq,ev,_,id,_,norm⟩ := model j E V jE jV
    exact_pack ⟨c,R,tr,src,KD,k,v,eq,ev,id,norm⟩
  obtain_dep ⟨_,U,_,pU,sub,ultra,norm,avoid⟩ :=
    cl_chain_seed_ultra_l (ZF.modelsKP Z) (ZF.separates_l Z) hw count oa fn dom ig gd union nested ideals compatible iD iJ pD pos
  obtain_dep ⟨W,R,G,c,P,C,T,h,b,B,Θ,e,ht,rel,pool,raw,hb,hc,below,sup,ord,iso⟩ :=
    cl_critical_initial_chain_l Z oa ⟨i,(dom i).mpr ⟨D,iD⟩⟩ fn dom union nested (fun j E jE => by
      obtain_dep ⟨V,jV⟩ := (gd j).mp ((dom j).mpr ⟨E,jE⟩)
      obtain_dep ⟨c,R,tr,src,KD,sep,k,v,eq,ev,lim,id,bounded,norm⟩ := model j E V jE jV
      exact_pack ⟨c,R,tr,src,KD,sep,k,v,eq,lim,id.1,bounded,norm,fun A av => avoid j V A jV (ev ▸ av)⟩)
      cuts ultra sub norm
  exact_pack ⟨U,W,R,G,c,P,C,T,h,b,B,Θ,e,pU,sub,ultra,norm,avoid,ht,rel,pool,raw,hb,hc,below,sup,ord,iso⟩

end YesMetaZFC.SetTheory.Pmax
