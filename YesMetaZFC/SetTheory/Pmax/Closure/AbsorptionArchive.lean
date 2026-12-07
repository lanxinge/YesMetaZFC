import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport
import YesMetaZFC.SetTheory.Pmax.Closure.LimitRowTable
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeFormula

/-! # 吸收所需的实际内部末档案及理想迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Cl_saved_native_d / cl_saved_native_m (ω z δ a J p) in M using K, K.1 :=
  ⟪∃ v : 19, Cl_limit_record_d(ω,z,δ,a,p,v) ∧ Formula.satisfies_extensionalEq_iff_eq(v[18] ,J)⟫

/-- 该末档案的每个实际坐标均属于保存它的传递行，含原行的理想坐标。 -/
noncomputable def Cl_saved_archive_d (D ω z δ a J p : M.Domain) : Prop :=
  ∃ v : Fin 19 → M.Domain, (∀ i, M.mem (v i) D) ∧ Cl_limit_record_d ω z δ a p v ∧ v 18 = J

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem cl_saved_native_iff_l {D c R : M.Domain} (sm : Smem_d I c D R) (tr : M.TransitiveSet D)
    (kp : (smdl_structure_l I (R := R) sm.1.2.1).Models KP)
    (ω z δ a J p : (smdl_structure_l I (R := R) sm.1.2.1).Domain) :
    Cl_saved_native_d ω z δ a J p ↔ Cl_saved_archive_d D ω.val z.val δ.val a.val J.val p.val := by
  let L := smdl_structure_l I (R := R) sm.1.2.1
  have move {v : Fin 19 → L.Domain} := cl_limit_record_image_l K kp
    (Subtype.val : L.Domain → M.Domain) (fun _ _ h => Subtype.ext h) (smem_full_l I sm tr)
    (ω := ω) (z := z) (δ := δ) (a := a) (p := p) (v := v)
  constructor
  · rintro ⟨v,archive,last⟩
    exact ⟨fun i => (v i).val,fun i => (v i).property,move.mp archive,congrArg Subtype.val last⟩
  · rintro ⟨v,own,archive,last⟩
    exact ⟨fun i => ⟨v i,own i⟩,move.mpr archive,Subtype.ext last⟩

/-- 沿同一个实际初等图双向搬运旧根的内部末档案。 -/
theorem cl_saved_archive_move_l {ω c X R d Y S f z δ a J p z' δ' a' J' p' : M.Domain}
    (hw : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (map : Smap_d I ω c d X Y f)
    (wX : M.mem ω X) (zz : Rd_entry_d z z' f) (dd : Rd_entry_d δ δ' f)
    (aa : Rd_entry_d a a' f) (jj : Rd_entry_d J J' f) (pp : Rd_entry_d p p' f) :
    Cl_saved_archive_d X ω z δ a J p ↔ Cl_saved_archive_d Y ω z' δ' a' J' p' := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  have ww := map.omega_l I Z hw tX tY src dst wX
  let v : Fin 6 → M.Domain := fun i => [ω,z,δ,a,J,p].get i
  let w : Fin 6 → M.Domain := fun i => [ω,z',δ',a',J',p'].get i
  have pairs : ∀ i, Rd_entry_d (v i) (w i) f :=
    Fin.cases ww (Fin.cases zz (Fin.cases dd (Fin.cases aa (Fin.cases jj (Fin.cases pp (fun i => Fin.elim0 i))))))
  let ρ : Env L 6 := ⟨fun i => ⟨v i,map.1.1.input_mem_of_pairMember (pairs i)⟩,fun _ => ⟨ω,wX⟩⟩
  let η : Env N 6 := ⟨fun i => ⟨w i,map.1.1.output_mem_of_pairMember (pairs i)⟩,
    fun _ => ⟨ω,map.1.1.output_mem_of_pairMember ww⟩⟩
  let φ : Formula 1 6 := cl_saved_native_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have closed : φ.FreeClosed := cl_saved_native_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  let kn := map.native_models_l Z hw src.1 dst.1 kp
  have left : Formula.satisfies ρ φ ↔ Cl_saved_archive_d X ω z δ a J p :=
    (cl_saved_native_sat_l kp ρ ..).trans (cl_saved_native_iff_l Z src tX kp ..)
  have right : Formula.satisfies η φ ↔ Cl_saved_archive_d Y ω z' δ' a' J' p' :=
    (cl_saved_native_sat_l kn η ..).trans (cl_saved_native_iff_l Z dst tY kn ..)
  exact left.symm.trans ((smap_source_l I Z hw src.1 dst.1 map φ closed ρ η pairs).trans right)

/-- 原行的整个成员集及每项保存档案一起运输，得到实际末行中的逐成员档案。 -/
theorem cl_saved_family_move_l {ω c X R d Y S f z δ a J A z' δ' a' J' A' : M.Domain}
    (hw : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (map : Smap_d I ω c d X Y f)
    (wX : M.mem ω X) (zz : Rd_entry_d z z' f) (dd : Rd_entry_d δ δ' f)
    (aa : Rd_entry_d a a' f) (jj : Rd_entry_d J J' f) (pp : Rd_entry_d A A' f) :
    (∀ p, M.mem p A → Kh_counted_in_d X ω p ∧ Cl_saved_archive_d X ω z δ a J p) ↔
    ∀ p, M.mem p A' → Kh_counted_in_d Y ω p ∧ Cl_saved_archive_d Y ω z' δ' a' J' p := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  have ww := map.omega_l I Z hw tX tY src dst wX
  let v : Fin 6 → M.Domain := fun i => [ω,z,δ,a,J,A].get i
  let w : Fin 6 → M.Domain := fun i => [ω,z',δ',a',J',A'].get i
  have pairs : ∀ i, Rd_entry_d (v i) (w i) f :=
    Fin.cases ww (Fin.cases zz (Fin.cases dd (Fin.cases aa (Fin.cases jj (Fin.cases pp (fun i => Fin.elim0 i))))))
  let ρ : Env L 6 := ⟨fun i => ⟨v i,map.1.1.input_mem_of_pairMember (pairs i)⟩,fun _ => ⟨ω,wX⟩⟩
  let η : Env N 6 := ⟨fun i => ⟨w i,map.1.1.output_mem_of_pairMember (pairs i)⟩,
    fun _ => ⟨ω,map.1.1.output_mem_of_pairMember ww⟩⟩
  let ψ : Formula 1 7 := cl_saved_native_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
  let φ : Formula 1 6 := .forallE (.imp (.mem .newest (.bound 6))
    (.conj (kh_counted_m (.bound 1) .newest) ψ))
  have closed : φ.FreeClosed := ⟨⟨rfl,rfl⟩,kh_counted_closed_l _ _ rfl rfl,
    cl_saved_native_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩
  have read {D e U : M.Domain} (sm : Smem_d I e D U) (tr : M.TransitiveSet D)
      (k : (smdl_structure_l I (R := U) sm.1.2.1).Models KP)
      (ξ : Env (smdl_structure_l I (R := U) sm.1.2.1) 6) :
      Formula.satisfies ξ φ ↔ ∀ p, M.mem p (ξ.bound 5).val →
        Kh_counted_in_d D (ξ.bound 0).val p ∧
        Cl_saved_archive_d D (ξ.bound 0).val (ξ.bound 1).val (ξ.bound 2).val (ξ.bound 3).val (ξ.bound 4).val p := by
    have item (p : (smdl_structure_l I (R := U) sm.1.2.1).Domain) :
        Formula.satisfies (ξ.push p) ψ ↔
        Cl_saved_archive_d D (ξ.bound 0).val (ξ.bound 1).val (ξ.bound 2).val (ξ.bound 3).val (ξ.bound 4).val p.val :=
      (cl_saved_native_sat_l k (ξ.push p) ..).trans (cl_saved_native_iff_l Z sm tr k ..)
    have small (p : (smdl_structure_l I (R := U) sm.1.2.1).Domain) :
        Formula.satisfies (ξ.push p) (kh_counted_m (.bound 1) .newest) ↔
        Kh_counted_in_d D (ξ.bound 0).val p.val :=
      kh_counted_native_sat_l Z sm tr (ξ.push p) (.bound 1) .newest
    have mem (p : (smdl_structure_l I (R := U) sm.1.2.1).Domain) :
        Formula.satisfies (ξ.push p) (.mem .newest (.bound 6)) ↔ M.mem p.val (ξ.bound 5).val :=
      (Formula.satisfies_mem_iff ..).trans (smem_member_l I sm.1 sm.2 p (ξ.bound 5))
    simp only [φ,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,mem,small,item]
    exact ⟨fun h p hp => h ⟨p,tr _ (ξ.bound 5).property _ hp⟩ hp,fun h p => h p.val⟩
  exact (read src tX kp ρ).symm.trans ((smap_source_l I Z hw src.1 dst.1 map φ closed ρ η pairs).trans
    (read dst tY (map.native_models_l Z hw src.1 dst.1 kp) η))

private theorem cl_saved_strength_from_l {ω Ω z p s D J : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z s)
    (inc : M.MemberSubset D Q.D)
    (ideals : ∀ X L, M.mem X D → Co_ns_trace0_d L X J → Co_ns_trace0_d L X Q.J.val)
    (count : Kh_counted_in_d D ω p) (saved : Cl_saved_archive_d D ω z Q.k.val Q.a.val J p) :
    Co_pmax_lt_d Z P Q := by
  obtain_dep ⟨v,own,record,ideal⟩ := saved
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨hist,last,tip,tr,sm,edge,_,param,jJ,_⟩ := cl_limit_record_read_l Z hw P root record
  have low : Co_ns_trace0_d (v 15) (v 12) J := ideal ▸
    (show Co_ns_trace0_d (v 15) (v 12) (v 18) from record.1.2.2.2.2.2.2.2.2)
  obtain_dep ⟨A,aD,h,hD,small⟩ := count
  exact_pack ⟨⟨A,inc A aD,h,inc h hD,small⟩,
    v 1,v 2,v 3,v 4,v 5,Q.k.val,v 11,v 12,v 13,v 14,v 15,last,hist.diagram,hist.linear,hist.first,
    hist.steps,hist.limits,tip,tr,sm,edge,inc _ (own 14),inc _ (own 12),param,jJ,ideals _ _ (own 12) low⟩

/-- 保存档案使用工作条件的实际理想时，直接读回严格加强。 -/
theorem cl_saved_exact_strength_l {ω Ω z p s : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z s)
    (count : Kh_counted_in_d Q.D ω p) (saved : Cl_saved_archive_d Q.D ω z Q.k.val Q.a.val Q.J.val p) :
    Co_pmax_lt_d Z P Q :=
  cl_saved_strength_from_l Z wf hw P Q (fun _ h => h) (fun _ _ _ h => h) count saved

/-- 上方原加强末行内的保存档案，借上方理想的实际迹，直接给出对档案根的严格加强。 -/
theorem cl_saved_strength_l {ω Ω z p s D J : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z s)
    (dQ : M.mem D Q.D) (tD : M.TransitiveSet D) (trace : Co_ns_trace0_d J D Q.J.val)
    (count : Kh_counted_in_d D ω p) (saved : Cl_saved_archive_d D ω z Q.k.val Q.a.val J p) :
    Co_pmax_lt_d Z P Q :=
  cl_saved_strength_from_l Z wf hw P Q (Q.transitive D dQ)
    (fun X _ hX low => ⟨fun x hx => ⟨(low.1 x hx).1,(trace.1 x (low.1 x hx).2).2⟩,
      fun x hx hy => low.2 x hx (trace.2 x (tD X hX x hx) hy)⟩) count saved

end YesMetaZFC.SetTheory.Pmax
