import YesMetaZFC.SetTheory.Descriptive.Coding.RelationCode
import YesMetaZFC.SetTheory.Descriptive.Topology.Space
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound

/-! # 用一个内部实数编码实际有限实数列 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Rs_cell_d / rs_cell_m (s i k) in M using I :=
  ⟪∃ r j y, rd_entry0_sat_l(i, r, s) ∧ rd_entry0_sat_l(j, y, r) ∧ oc_pair_sat_l(j, y, k)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Rs_code_d / rs_code_m (ω s b) in M using I :=
  ⟪∀ i k, Rs_cell_d(s, i, k) ↔ i ∈ ω ∧ k ∈ ω ∧ (∃ u ∈ ω, ∃ v ∈ ω, oc_pair_sat_l(i, k, u) ∧
    KP.succ0_sat_l(v, u) ∧ rd_entry0_sat_l(u, v, b))⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 约定所有其余坐标都取零，以固定整个二值实数。 -/
set_predicate Rs_pack_d / rs_pack_m (ω s b) in M using I, (Extensional M) :=
  ⟪bc_binary_sat_l(ω,b) ∧ ∀ k,
    (∃ v, KP.succ0_sat_l(v,k) ∧ rd_entry0_sat_l(k,v,b)) ↔ k ∈ ω ∧
      (∃ i ∈ ω, ∃ j ∈ ω, oc_pair_sat_l(i,j,k) ∧ Rs_cell_d(s,i,j))⟫

/-- 实际有限参数列的内部长度可以非标准；编码不需单独保存长度。 -/
theorem rs_pack_exists_l (z : M.Models ZF) {ω B n s : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B) (hn : M.mem n ω)
    (seq : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) s n B) :
    ∃ b, M.mem b B ∧ Rs_pack_d (kp_pair_l (ZF.modelsKP z)) ω s b ∧
      Rs_code_d (kp_pair_l (ZF.modelsKP z)) ω s b := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let σ : Env M 1 := ⟨fun _ => s,fun _ => s⟩
  let φ : BinarySchema 1 := { code := closedₛ rs_cell_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨R,rel,read⟩ := ZF.exists_setRelationOn_of_denote z I φ σ ω
  have cell i k : Rd_entry_d i k R ↔ Rs_cell_d I s i k := by
    have now : φ.denote σ i k ↔ Rs_cell_d I s i k := readₛ rs_cell_sat_l I z.1 ..
    refine (read i k).trans ⟨fun h => now.mp h.2.2,?_⟩
    rintro ⟨r,j,y,ir,jy,pair⟩
    have f := (space.2 r).mp (seq.output_mem_of_pairMember ir)
    exact ⟨(space.1.isOrdinal kp).transitive n hn i (seq.input_mem_of_pairMember ir),
      oc_pair_natural_l I z space.1 (f.input_mem_of_pairMember jy) (f.output_mem_of_pairMember jy) pair,
      now.mpr ⟨r,j,y,ir,jy,pair⟩⟩
  obtain_dep ⟨b,bb,encoded,rows⟩ := bc_edges_encode_l z space.1 rel
  refine ⟨b,(space.2 b).mpr (fn0_function_l kp bb.1),⟨bb,fun k => (rows k).trans ?_⟩,
    fun i k => (cell i k).symm.trans (encoded i k)⟩
  exact and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => cell i j

/-- 只需恢复原实参数列时，取规范载荷的解码证书即可。 -/
theorem rs_code_exists_l (z : M.Models ZF) {ω B n s : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B) (hn : M.mem n ω)
    (seq : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) s n B) :
    ∃ b, M.mem b B ∧ Rs_code_d (kp_pair_l (ZF.modelsKP z)) ω s b :=
  (rs_pack_exists_l z space hn seq).imp fun _ h => ⟨h.1,h.2.2⟩

theorem rs_pack_unique_l (z : M.Models ZF) {ω s b c : M.Domain}
    (h : Rs_pack_d (kp_pair_l (ZF.modelsKP z)) ω s b)
    (k : Rs_pack_d (kp_pair_l (ZF.modelsKP z)) ω s c) : b = c := by
  let kp := ZF.modelsKP z
  exact (fn0_function_l kp h.1.1).1.1.eq_of_pairMember_iff z.1 (fn0_function_l kp k.1.1).1.1
    (fun i => h.1.row_iff_l kp k.1 ((h.2 i).trans (k.2 i).symm))

/-- 每一行在长度 d 以下的输入图相同，则两个规范载荷也在同一长度下相同。 -/
theorem rs_pack_prefix_l (z : M.Models ZF) {ω B n d q q' b b' : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B) (dw : M.mem d ω)
    (f : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) q n B)
    (f' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) q' n B)
    (p : Rs_pack_d (kp_pair_l (ZF.modelsKP z)) ω q b)
    (p' : Rs_pack_d (kp_pair_l (ZF.modelsKP z)) ω q' b')
    (near : ∀ i r s, Rd_entry_d i r q → Rd_entry_d i s q' →
      ∀ j, M.mem j d → ∀ v, Rd_entry_d j v r ↔ Rd_entry_d j v s) :
    ∀ k, M.mem k d → ∀ v, Rd_entry_d k v b ↔ Rd_entry_d k v b' := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  have ow := space.1.isOrdinal kp
  have move {q q' b b' : M.Domain} (f : M.IsSetFunctionFromTo I q n B)
      (f' : M.IsSetFunctionFromTo I q' n B) (p : Rs_pack_d I ω q b) (p' : Rs_pack_d I ω q' b')
      (near : ∀ i r s, Rd_entry_d i r q → Rd_entry_d i s q' →
        ∀ j, M.mem j d → ∀ v, Rd_entry_d j v r → Rd_entry_d j v s)
      (k : M.Domain) (kd : M.mem k d) (h : ∃ v, M.SuccessorOf v k ∧ Rd_entry_d k v b) :
      ∃ v, M.SuccessorOf v k ∧ Rd_entry_d k v b' := by
    obtain_dep ⟨kw,i,iw,l,lw,outer,r,j,v,ir,jv,inner⟩ := (p.2 k).mp h
    have fr := (space.2 r).mp (f.output_mem_of_pairMember ir)
    have jw := fr.input_mem_of_pairMember jv
    have vw := fr.output_mem_of_pairMember jv
    have jk : M.MemberSubset j k := fun a ha => oc_pair_right_bound_l I z space.1 iw lw outer a
      (oc_pair_left_bound_l I z space.1 jw vw inner a ha)
    have jd := ordinal_down_l kp (ow.mem jw) (ow.mem dw) jk kd
    obtain_dep ⟨s,_,is⟩ := f'.2.2 i (f.input_mem_of_pairMember ir)
    exact (p'.2 k).mpr ⟨kw,i,iw,l,lw,outer,s,j,v,is,near i r s ir is j jd v jv,inner⟩
  intro k kd
  exact p.1.row_iff_l kp p'.1
    ⟨move f f' p p' (fun i r s ir is j jd v => (near i r s ir is j jd v).mp) k kd,
      move f' f p' p (fun i s r is ir j jd v => (near i r s ir is j jd v).mpr) k kd⟩

theorem rs_code_unique_l (z : M.Models ZF) {ω B n m s t b : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B)
    (fs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) s n B)
    (ft : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) t m B)
    (sc : Rs_code_d (kp_pair_l (ZF.modelsKP z)) ω s b)
    (tc : Rs_code_d (kp_pair_l (ZF.modelsKP z)) ω t b) : s = t := by
  let I := kp_pair_l (ZF.modelsKP z)
  have row {s t n m : M.Domain} (fs : M.IsSetFunctionFromTo I s n B) (ft : M.IsSetFunctionFromTo I t m B)
      (read : ∀ i k, Rs_cell_d I s i k ↔ Rs_cell_d I t i k) {i r : M.Domain} (ir : Rd_entry_d i r s) :
      Rd_entry_d i r t := by
    have fr := (space.2 r).mp (fs.output_mem_of_pairMember ir)
    obtain_dep ⟨j,_,hj⟩ := space.1.1.1
    obtain_dep ⟨y,hy,jy⟩ := fr.2.2 j hj
    have o := space.1.isOrdinal (ZF.modelsKP z)
    obtain_dep ⟨v,pair⟩ := oc_pair_exists_l I z (o.mem hj) (o.mem hy)
    obtain_dep ⟨u,_,_,iu,_,_⟩ := (read i v).mp ⟨r,j,y,ir,jy,pair⟩
    have fu := (space.2 u).mp (ft.output_mem_of_pairMember iu)
    have same j y (jy : Rd_entry_d j y r) : Rd_entry_d j y u := by
      obtain_dep ⟨v,pair⟩ := oc_pair_exists_l I z (o.mem (fr.input_mem_of_pairMember jy)) (o.mem (fr.output_mem_of_pairMember jy))
      obtain_dep ⟨u',j',y',iu',j'y',p⟩ := (read i v).mp ⟨r,j,y,ir,jy,pair⟩
      obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I z pair p
      exact ft.1.2 i u' u iu' iu ▸ j'y'
    have eq : r = u := fr.1.1.eq_of_pairMember_iff z.1 fu.1.1 (fun j y => ⟨same j y,fun jy => by
      obtain_dep ⟨v,_,jv⟩ := fr.2.2 j (fu.input_mem_of_pairMember jy)
      exact (fu.1.2 j v y (same j v jv) jy) ▸ jv⟩)
    exact eq.symm ▸ iu
  have read i k := (sc i k).trans (tc i k).symm
  exact fs.1.1.eq_of_pairMember_iff z.1 ft.1.1 (fun i r =>
    ⟨row fs ft read,row ft fs (fun i k => (read i k).symm)⟩)

end YesMetaZFC.SetTheory.Descriptive
