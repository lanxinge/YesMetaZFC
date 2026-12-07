import YesMetaZFC.SetTheory.Pmax.Condition.ConditionOrder
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointAgreement
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingReal

/-! # 从 Pmax 条件公理取得可迭代的规范族 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem co_ad_height_omega_l {L : Structure.{u}} (k : L.Models KP) {w κ : L.Domain}
    (hw : L.IsOmega w) (height : L.IsHartogsNumber (kp_pair_l k) κ w) : L.mem w κ := by
  let ψ : Delta0BinarySchema 0 := {code := closedₛ Formula.extensionalEq (.bound 1) .newest,delta0 := deltaₛ .atom ..}
  let ρ : Env L 0 := ⟨Fin.elim0,fun _ => w⟩
  let φ := S1_binary.of_delta0 ψ
  have read i j : φ.schema.denote ρ i j ↔ i = j :=
    (S1_binary.of_delta0_sat_l ψ ρ i j).trans (readₛ Formula.satisfies_extensionalEq_iff_eq k.1 ..)
  obtain_dep ⟨f,fn,eq⟩ := s1_function_l k φ ρ w w (fun i _ => ⟨i,(read i i).mpr rfl⟩)
    (fun i _ j q hj hq => ((read i j).mp hj).symm.trans ((read i q).mp hq))
    (fun i iw j h => (read i j).mp h ▸ iw)
  refine (height.2 w (hw.isOrdinal k)).mpr ⟨f,fn0_function_l k fn,?_⟩
  intro i j y iy jy
  exact ((read i y).mp ((eq i y).mp iy).2).trans ((read j y).mp ((eq j y).mp jy).2).symm

include Z in
/-- 上一步运输过来的原规范族可在任意传递迭代行内重新用于 MA 编码。 -/
theorem co_ad_native_code_l {L : Structure.{u}} (k : L.Models KP) (wf : WellFounded M.mem)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a v, M.mem v (e a) ↔ ∃ b, L.mem b a ∧ e b = v)
    (sep : Sep_schema_d L) {w κ V a x G B : L.Domain}
    (hw : L.IsOmega w) (mw : M.IsOmega (e w)) (height : L.IsHartogsNumber (kp_pair_l k) κ w)
    (pow : L.IsPowerSetOf V κ) (ma : Co_ma_le_d (kp_pair_l k) w κ)
    (aκ : L.MemberSubset a κ) (xw : L.MemberSubset x w) (norm : Co_ad_norm_d w κ a x G) :
    ∃ y, Co_code_real_d w B G y := by
  have wfL : WellFounded L.mem := Subrelation.wf (fun h => (image_member_l e ei full).mpr h) (InvImage.wf e wf)
  have wκ := co_ad_height_omega_l k hw height
  have sub := height.1.transitive w wκ
  have xκ : L.MemberSubset x κ := fun r rx => sub r (xw r rx)
  obtain_dep ⟨Y,fn,rows⟩ := co_ad_norm_rows_l Z k wfL e ei full hw mw height.1 aκ xκ norm
  obtain_dep ⟨X,C,grid,idx⟩ := co_ad_task_index_l Z k sep e ei full hw mw height
  exact co_ad_ma_code_l k sep wfL hw sub height.1 pow fn rows grid idx ma

/-- 直接取原条件的实数见证。构造只用条件的 KP、分离和相对 Hartogs 条款。 -/
theorem Co_pmax_condition_d.ad_norm_l {ω Ω z p : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) :
    let L := smdl_structure_l I (R := P.R) P.src.1.2.1
    ∃ x G : L.Domain, Co_parameter_witness_d P.kpD P.w P.k P.a x ∧ Co_ad_norm_d P.w P.k P.a x G := by
  dsimp only
  let L := smdl_structure_l I (R := P.R) P.src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have wfL : WellFounded L.mem := Subrelation.wf
    (fun h => (image_member_l e ei full).mpr h) (InvImage.wf e wf)
  let K : L.Models KPi := KPi.models_iff_l.mpr ⟨P.kpD,fun _ _ h u => wfL.induction u h⟩
  have sep : Sep_schema_d L := Co_zf_core_d.separates_l P.circle.core
  obtain_dep ⟨x,hx⟩ := P.parameter
  obtain_dep ⟨ak,xw,S,seed,count⟩ := hx
  have wκ := co_ad_height_omega_l P.kpD P.omega P.height
  have xκ : L.MemberSubset x P.k := fun r rx => P.height.1.transitive P.w wκ r (xw r rx)
  have mw : M.IsOmega (e P.w) := Eq.mpr (congrArg M.IsOmega P.omega_eq) hw
  obtain_dep ⟨G,_,g⟩ := co_ad_norm_exists_l Z wf K e ei full sep P.omega mw ak xκ seed count
  exact ⟨x,G,⟨ak,xw,S,seed,count⟩,g⟩

/-- 从原条件的 MA 及有界算术直接编码任意内部序数子集。 -/
theorem Co_pmax_condition_d.ad_code_l {ω Ω z p : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    {x G B : (smdl_structure_l I (R := P.R) P.src.1.2.1).Domain}
    (witness : Co_parameter_witness_d P.kpD P.w P.k P.a x)
    (norm : Co_ad_norm_d P.w P.k P.a x G) :
    ∃ y, Co_code_real_d P.w B G y := by
  let L := smdl_structure_l I (R := P.R) P.src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have sep : Sep_schema_d L := Co_zf_core_d.separates_l P.circle.core
  have mw : M.IsOmega (e P.w) := Eq.mpr (congrArg M.IsOmega P.omega_eq) hw
  obtain_dep ⟨V,_,pow,_⟩ := P.circle.double_power
  let ρ : Env L 2 := ⟨Fin.cases P.w (fun _ => P.k),fun _ => P.w⟩
  have ma := (co_ma_le_sat_l (kp_pair_l P.kpD) P.kpD.1 ρ (.bound 0) (.bound 1)).mp P.ma
  exact co_ad_native_code_l Z P.kpD wf e ei full sep P.omega mw P.height pow ma witness.1 witness.2.1 norm

/-- 一个实际原箭头把规范族、MA、分离及第一不可数序数一起送到同一传递迭代行。 -/
theorem Co_pmax_condition_d.ad_code_row_l {ω Ω z p d Y S j κ b g : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) (hw : M.IsOmega ω)
    (last : Smem_d I d Y S) (tr : M.TransitiveSet Y) (map : Smap_d I ω P.c d P.D Y j)
    (kk : Rd_entry_d P.k.val κ j) (ab : Rd_entry_d P.a.val b j)
    {x G : (smdl_structure_l I (R := P.R) P.src.1.2.1).Domain}
    (wit : Co_parameter_witness_d P.kpD P.w P.k P.a x)
    (norm : Co_ad_norm_d P.w P.k P.a x G) (gg : Rd_entry_d G.val g j) :
    let N := smdl_structure_l I (R := S) last.1.2.1
    let k := map.native_models_l Z hw P.src.1 last.1 P.kpD
    let η : N.Domain := ⟨κ,map.1.1.output_mem_of_pairMember kk⟩
    let B : N.Domain := ⟨b,map.1.1.output_mem_of_pairMember ab⟩
    let F : N.Domain := ⟨g,map.1.1.output_mem_of_pairMember gg⟩
    ∃ wY : M.mem ω Y, ∃ xY : M.mem x.val Y,
      Sep_schema_d N ∧ N.IsOmega ⟨ω,wY⟩ ∧ N.IsHartogsNumber (kp_pair_l k) η ⟨ω,wY⟩ ∧
      Co_ma_le_d (kp_pair_l k) ⟨ω,wY⟩ η ∧ N.MemberSubset B η ∧ N.MemberSubset ⟨x.val,xY⟩ ⟨ω,wY⟩ ∧
      Co_ad_norm_d (M := N) ⟨ω,wY⟩ η B ⟨x.val,xY⟩ F := by
  dsimp only
  let L := smdl_structure_l I (R := P.R) P.src.1.2.1
  let N := smdl_structure_l I (R := S) last.1.2.1
  have wD : M.mem ω P.D := Eq.mp (congrArg (fun i => M.mem i P.D) P.omega_eq) P.w.property
  have xw : M.MemberSubset x.val ω := by
    intro i ix
    obtain ⟨a,ax,rfl⟩ := (smem_full_l I P.src P.transitive x i).mp ix
    exact Eq.mp (congrArg (M.mem a.val) P.omega_eq) ((smem_member_l I P.src.1 P.src.2 a P.w).mp (wit.2.1 a ax))
  have wx := map.omega_l I Z hw P.transitive tr P.src last wD
  have xr := ec_subset_omega_fixed_l Z hw P.transitive tr P.src last map wD x.property xw
  let ρ : Env L 5 := ⟨fun i => [P.w,P.k,P.a,x,G].get i,fun _ => P.w⟩
  let w : N.Domain := ⟨ω,map.1.1.output_mem_of_pairMember wx⟩
  let k₀ : N.Domain := ⟨κ,map.1.1.output_mem_of_pairMember kk⟩
  let η : Env N 5 := ⟨fun i => [w,k₀,⟨b,map.1.1.output_mem_of_pairMember ab⟩,
    ⟨x.val,map.1.1.output_mem_of_pairMember xr⟩,⟨g,map.1.1.output_mem_of_pairMember gg⟩].get i,fun _ => w⟩
  have ww : Rd_entry_d P.w.val ω j := Eq.mpr (congrArg (fun i => Rd_entry_d i ω j) P.omega_eq) wx
  have rows : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j :=
    Fin.cases ww (Fin.cases kk (Fin.cases ab (Fin.cases xr (Fin.cases gg (fun i => Fin.elim0 i)))))
  have nat := (co_ad_norm_smap_l Z hw P.src.1 last.1 map P.kpD ρ η rows).mp norm
  have core := map.native_models_l Z hw P.src.1 last.1 P.circle.core
  let k := map.native_models_l Z hw P.src.1 last.1 P.kpD
  let σ : Env L 2 := ⟨Fin.cases P.w (fun _ => P.k),fun _ => P.w⟩
  let τ : Env N 2 := ⟨Fin.cases w (fun _ => k₀),fun _ => w⟩
  have move (φ : Formula 1 2) (cl : φ.FreeClosed) :=
    smap_source_l I Z hw P.src.1 last.1 map φ cl σ τ (Fin.cases ww (fun _ => kk))
  have nw := (Formula.satisfies_isOmega_iff τ (.bound 0)).mp
    ((move (Formula.isOmega (.bound 0)) (Formula.isOmega_freeClosed _ rfl)).mp
      ((Formula.satisfies_isOmega_iff σ (.bound 0)).mpr P.omega))
  have height := (hartogs_sat_l (kp_pair_l k) k.1 τ (.bound 1) (.bound 0)).mp
    ((move (hartogs_m kpair_convention_l (.bound 1) (.bound 0))
      (hartogs_m_freeClosed _ _ _ rfl rfl)).mp
      ((hartogs_sat_l (kp_pair_l P.kpD) P.kpD.1 σ (.bound 1) (.bound 0)).mpr P.height))
  have ma := (co_ma_le_sat_l (kp_pair_l k) k.1 τ (.bound 0) (.bound 1)).mp
    ((move co_prepared_ma_m co_prepared_ma_closed_l).mp P.ma)
  have sub (i h : Fin 5) (in' : L.MemberSubset (ρ.bound i) (ρ.bound h)) :
      N.MemberSubset (η.bound i) (η.bound h) :=
    (Formula.satisfies_subset_iff η (.bound i) (.bound h)).mp
      ((smap_source_l I Z hw P.src.1 last.1 map (Formula.subset (.bound i) (.bound h))
        (by simp -implicitDefEqProofs) ρ η rows).mp
        ((Formula.satisfies_subset_iff ρ (.bound i) (.bound h)).mpr in'))
  exact_pack ⟨w.property,map.1.1.output_mem_of_pairMember xr,Co_zf_core_d.separates_l core,nw,height,ma,
    sub 2 1 wit.1,sub 3 0 wit.2.1,nat⟩

/-- 读出原规范族在实际末箭头下的像。 -/
theorem Co_pmax_condition_d.ad_norm_end_l {ω Ω z p d Y S j κ b g : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) (hw : M.IsOmega ω)
    (last : Smem_d I d Y S) (tr : M.TransitiveSet Y) (map : Smap_d I ω P.c d P.D Y j)
    (kk : Rd_entry_d P.k.val κ j) (ab : Rd_entry_d P.a.val b j)
    {x G : (smdl_structure_l I (R := P.R) P.src.1.2.1).Domain}
    (wit : Co_parameter_witness_d P.kpD P.w P.k P.a x)
    (norm : Co_ad_norm_d P.w P.k P.a x G) (gg : Rd_entry_d G.val g j) :
    Co_ad_norm_d ω κ b x.val g := by
  obtain_dep ⟨wY,xY,_,_,_,_,_,_,native⟩ := P.ad_code_row_l Z hw last tr map kk ab wit norm gg
  let N := smdl_structure_l I (R := S) last.1.2.1
  let k := map.native_models_l Z hw P.src.1 last.1 P.kpD
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  exact co_ad_norm_image_l k (ZF.modelsKP Z) e ei (smem_full_l I last tr) native

/-- 同高度同参数的两条真实末箭头，对同一原规范族给出同一个实际末端图。 -/
theorem Co_pmax_condition_d.ad_end_agree_l {ω Ω z p d e Y V S T j l κ b g h : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (left : Smem_d I d Y S) (right : Smem_d I e V T) (trY : M.TransitiveSet Y) (trV : M.TransitiveSet V)
    (jl : Smap_d I ω P.c d P.D Y j) (jr : Smap_d I ω P.c e P.D V l)
    (k₀ : Rd_entry_d P.k.val κ j) (k₁ : Rd_entry_d P.k.val κ l)
    (a₀ : Rd_entry_d P.a.val b j) (a₁ : Rd_entry_d P.a.val b l)
    {x G : (smdl_structure_l I (R := P.R) P.src.1.2.1).Domain}
    (witness : Co_parameter_witness_d P.kpD P.w P.k P.a x)
    (norm : Co_ad_norm_d P.w P.k P.a x G) (gg : Rd_entry_d G.val g j) (hh : Rd_entry_d G.val h l) : g = h := by
  let L := smdl_structure_l I (R := P.R) P.src.1.2.1
  let k := ZF.modelsKP Z
  let f : L.Domain → M.Domain := Subtype.val
  have fi : Function.Injective f := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have mem (x y : L.Domain) := smem_member_l I P.src.1 P.src.2 x y
  have up {u v : L.Domain} (sub : L.MemberSubset u v) : M.MemberSubset u.val v.val := by
    intro a au
    obtain ⟨r,ru,rfl⟩ := (full u a).mp au
    exact (mem r v).mp (sub r ru)
  have ow : M.IsOrdinal P.k.val := image_ordinal_l f fi full P.kpD.1 (fun _ => KP.mem_minimal_exists_d k) P.height.1
  have ord := Smap_d.ordinal_l Z hw P.transitive trY P.src left jl k₀ ow
  have bκ := (Smap_d.subset_l Z hw P.transitive trY P.src left jl a₀ k₀).mp (up witness.1)
  have wD : M.mem ω P.D := Eq.mp (congrArg (fun i => M.mem i P.D) P.omega_eq) P.w.property
  have wκ := (mem P.w P.k).mp (co_ad_height_omega_l P.kpD P.omega P.height)
  have w0κ : M.mem ω P.k.val := Eq.mp (congrArg (fun i => M.mem i P.k.val) P.omega_eq) wκ
  have w1κ := (Smap_d.member_l I Z hw P.src left jl (jl.omega_l I Z hw P.transitive trY P.src left wD) k₀).mp w0κ
  have xw : M.MemberSubset x.val ω := Eq.mp (congrArg (M.MemberSubset x.val) P.omega_eq) (up witness.2.1)
  exact co_ad_norm_unique_l Z wf ord bκ (fun i hi => ord.transitive ω w1κ i (xw i hi))
    (P.ad_norm_end_l Z hw left trY jl k₀ a₀ witness norm gg)
    (P.ad_norm_end_l Z hw right trV jr k₁ a₁ witness norm hh)

end YesMetaZFC.SetTheory.Pmax
