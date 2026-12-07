import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSequence
import YesMetaZFC.SetTheory.Pmax.Hull.InternalProjection
import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSyntax

section _merged_0_TemplateWitnessSyntax
/-! # 从量词模板的正枝回收子模板的实际见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 参数依次为 ω、实数集、配对定义域和表、零、两个长度、两套字母和两棵正树。 -/
noncomputable def Kq_witness_d (X : M.Domain) (v : Fin 11 → M.Domain) : Prop :=
  ∀ s, M.mem s X → Fn0_d (v 5) (v 1) s → ∃ b, M.mem b X ∧ Kq_pack_d (v 0) (v 1) (v 2) (v 3) (v 5) s b ∧
    ((∃ f, M.mem f X ∧ Mh_branch_d (v 0) (v 7) (v 9) b f) →
      ∃ y, M.mem y (v 1) ∧ ∃ t, M.mem t X ∧ ∃ z, M.mem z X ∧
        Kq_cons_d (v 1) (v 4) (v 5) (v 6) s y t ∧ Kq_pack_d (v 0) (v 1) (v 2) (v 3) (v 6) t z ∧
        ∃ f, M.mem f X ∧ Mh_branch_d (v 0) (v 8) (v 10) z f)

private noncomputable def kq_witness_m : Formula 1 11 :=
  let core : Formula 1 16 :=
    .conj (kq_cons_m (.bound 6) (.bound 9) (.bound 10) (.bound 11) (.bound 4) (.bound 2) (.bound 1))
      (.conj (kq_pack_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 11) (.bound 1) .newest)
        (mh_projection_m (.bound 5) (.bound 13) (.bound 15) .newest))
  let step : Formula 1 13 := Formula.existsMem (.bound 3) (.existsE (.existsE core))
  let body : Formula 1 12 := .existsE
    (.conj (kq_pack_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 7) (.bound 1) .newest)
      (.imp (mh_projection_m (.bound 2) (.bound 9) (.bound 11) .newest) step))
  .forallE (.imp (fn0_m (.bound 6) (.bound 2) .newest) body)

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

private theorem kq_fn_model_l {X c R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    {n} (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (A B f : Term n) :
    Formula.satisfies ρ (fn0_m A B f) ↔ Fn0_d (A.eval ρ).val (B.eval ρ).val (f.eval ρ).val := by
  refine (smem_delta_image_l I src tr (fn0_delta_l ..) ρ).trans ?_
  simpa only [@eval_image_env_l (smdl_structure_l I (R := R) src.1.2.1) M Subtype.val] using
    fn0_sat_l Z.1 (image_env_l Subtype.val ρ) A B f

private theorem kq_pack_model_l {X c R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    {n} (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (ω B L J a s b : Term n) :
    Formula.satisfies ρ (kq_pack_m ω B L J a s b) ↔
      Kq_pack_d (ω.eval ρ).val (B.eval ρ).val (L.eval ρ).val (J.eval ρ).val (a.eval ρ).val (s.eval ρ).val (b.eval ρ).val := by
  refine (smem_delta_image_l I src tr (kq_pack_delta_l ..) ρ).trans ?_
  simpa only [@eval_image_env_l (smdl_structure_l I (R := R) src.1.2.1) M Subtype.val] using
    kq_pack_sat_l Z.1 (image_env_l Subtype.val ρ) ω B L J a s b

private theorem kq_cons_model_l {X c R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    {n} (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (B o a b s x t : Term n) :
    Formula.satisfies ρ (kq_cons_m B o a b s x t) ↔
      Kq_cons_d (B.eval ρ).val (o.eval ρ).val (a.eval ρ).val (b.eval ρ).val (s.eval ρ).val (x.eval ρ).val (t.eval ρ).val := by
  refine (smem_delta_image_l I src tr (kq_cons_delta_l ..) ρ).trans ?_
  simpa only [@eval_image_env_l (smdl_structure_l I (R := R) src.1.2.1) M Subtype.val] using
    kq_cons_sat_l Z.1 (image_env_l Subtype.val ρ) B o a b s x t

private theorem kq_witness_model_l {X c R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 11) :
    Formula.satisfies ρ kq_witness_m ↔ Kq_witness_d X (fun i => (ρ.bound i).val) := by
  simp only [kq_witness_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_exists_iff,
    Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kq_fn_model_l Z src tr,kq_pack_model_l Z src tr,
    kq_cons_model_l Z src tr,mh_projection_model_l Z src tr,smem_member_l I src.1 src.2,Kq_witness_d]
  constructor
  · intro h s sx fs
    obtain_dep ⟨b,pack,h⟩ := h ⟨s,sx⟩ fs
    refine ⟨b.val,b.property,pack,fun p => ?_⟩
    obtain_dep ⟨y,yb,t,z,cons,pack',g⟩ := h p
    exact_pack ⟨y.val,yb,t.val,t.property,z.val,z.property,cons,pack',g⟩
  · intro h s fs
    obtain_dep ⟨b,bx,pack,h⟩ := h s.val s.property fs
    refine ⟨⟨b,bx⟩,pack,fun p => ?_⟩
    obtain_dep ⟨y,yb,t,tx,z,zx,cons,pack',g⟩ := h p
    exact_pack ⟨⟨y,tr (ρ.bound 1).val (ρ.bound 1).property y yb⟩,yb,⟨t,tx⟩,⟨z,zx⟩,cons,pack',g⟩

/-- 全称见证句沿同一个工作模型初等图运输。其结论量化目标模型的全部实参数列。 -/
theorem kq_witness_move_l {ω X c R Y d S j : M.Domain} (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    {v w : Fin 11 → M.Domain} (points : ∀ i, Rd_entry_d (v i) (w i) j) :
    Kq_witness_d X v ↔ Kq_witness_d Y w := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  let f := map.1.1
  let ρ : Env L 11 := ⟨fun i => ⟨v i,f.input_mem_of_pairMember (points i)⟩,
    fun _ => ⟨v 0,f.input_mem_of_pairMember (points 0)⟩⟩
  let σ : Env N 11 := ⟨fun i => ⟨w i,f.output_mem_of_pairMember (points i)⟩,
    fun _ => ⟨w 0,f.output_mem_of_pairMember (points 0)⟩⟩
  have closed : kq_witness_m.FreeClosed := by
    simp -implicitDefEqProofs [kq_witness_m,mh_projection_m,Definitional.Formula.FreeClosed]
  exact (kq_witness_model_l Z src trX ρ).symm.trans
    ((smap_source_l I Z hw src.1 dst.1 map kq_witness_m closed ρ σ points).trans (kq_witness_model_l Z dst trY σ))

/-- 模型中的实数集在完整初等图下仍精确包含目标已有的全部实数。 -/
theorem kq_reals_move_l {ω X c R Y d S j B C : M.Domain} (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (ww : Rd_entry_d ω ω j) (bc : Rd_entry_d B C j) :
    (∀ x, M.mem x X → (M.mem x B ↔ Fn0_d ω ω x)) ↔
      (∀ x, M.mem x Y → (M.mem x C ↔ Fn0_d ω ω x)) := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  let f := map.1.1
  let ρ : Env L 2 := ⟨Fin.cases ⟨ω,f.input_mem_of_pairMember ww⟩ (fun _ => ⟨B,f.input_mem_of_pairMember bc⟩),
    fun _ => ⟨ω,f.input_mem_of_pairMember ww⟩⟩
  let σ : Env N 2 := ⟨Fin.cases ⟨ω,f.output_mem_of_pairMember ww⟩ (fun _ => ⟨C,f.output_mem_of_pairMember bc⟩),
    fun _ => ⟨ω,f.output_mem_of_pairMember ww⟩⟩
  let φ : Formula 1 2 := .forallE (.iff (.mem .newest (.bound 2)) (fn0_m (.bound 1) (.bound 1) .newest))
  have read {a K U : M.Domain} (h : Smem_d I a K U) (tr : M.TransitiveSet K)
      (e : Env (smdl_structure_l I (R := U) h.1.2.1) 2) :
      Formula.satisfies e φ ↔ ∀ x, M.mem x K → (M.mem x (e.bound 1).val ↔ Fn0_d (e.bound 0).val (e.bound 0).val x) := by
    simp only [φ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
      smem_member_l I h.1 h.2,kq_fn_model_l Z h tr]
    exact ⟨fun proof x hx => proof ⟨x,hx⟩,fun proof x => proof x.val x.property⟩
  exact (read src trX ρ).symm.trans
    ((smap_source_l I Z hw src.1 dst.1 map φ (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) ρ σ
      (Fin.cases ww (fun _ => bc))).trans (read dst trY σ))

end YesMetaZFC.SetTheory.Pmax
end _merged_0_TemplateWitnessSyntax

section _merged_1_TemplateWitness
/-! # 量词见证命题来自真实的相邻模板 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- R 区返回的正树真值方程。每个参数列使用原来的 `Rs_pack_d` 载荷。 -/
noncomputable def Kq_template_d (J : kpair_convention_l.Interpretation M) (ω A B P F T : M.Domain)
    {n : Nat} (φ : Rt_form_m n) : Prop :=
  ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) B) → ∃ s b, Wt_seq_d J v s ∧ M.mem b B ∧ Rs_pack_d J ω s b ∧
    (Tp_projection_d J ω ω P F T b ↔ Rt_truth_d A B φ v)

/-- 标准值列及其二值码唯一，故模板的真值方程适用于后来在任何模型中取得的同一载荷。 -/
theorem Kq_template_d.truth_l {n : Nat} {ω A B P F T s b : M.Domain} {φ : Rt_form_m n}
    (repr : Kq_template_d I ω A B P F T φ) {v : Fin n → M.Domain} (vB : ∀ i, M.mem (v i) B)
    (seq : Wt_seq_d I v s) (pack : Rs_pack_d I ω s b) :
    Tp_projection_d I ω ω P F T b ↔ Rt_truth_d A B φ v := by
  obtain_dep ⟨t,z,ts,_,pz,truth⟩ := repr v vB
  have e := ts.unique_l I Z.1 seq
  subst t
  exact (rs_pack_unique_l Z pz pack) ▸ truth

/-- 在原遗传片段中逐项兑现实际见证句。参数图、子公式的载荷、分支分别
    由有限积、实际实数集和子树的传递闭包界住。 -/
theorem kq_witness_hmem_l {n : Nat} {ω θ K A B L J o a b P F T Q G U : M.Domain} {φ : Rt_form_m (n+1)}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (bK : M.mem B K) (uK : M.mem U K) (ba : Baire_d I ω B)
    (zero : Num_d 0 o) (na : Num_d n a) (ab : M.SuccessorOf b a)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (fs : Fseq_space_d I ω P F) (gs : Fseq_space_d I ω Q G)
    (parent : Kq_template_d I ω A B P F T (.existsR φ)) (child : Kq_template_d I ω A B Q G U φ) :
    Kq_witness_d K (fun i : Fin 11 => [ω,B,L,J,o,a,b,P,Q,T,U].get i) := by
  intro s _ fn
  change Fn0_d a B s at fn
  have real r (rb : M.mem r B) := fn0_of_function_l kp ((ba.2 r).mp rb)
  obtain_dep ⟨v,vs,vB⟩ := wt_seq_decode_l I kp na (fn0_function_l kp fn)
  obtain_dep ⟨s₀,z,s₀v,zB,pz,read⟩ := parent v vB
  have eq := s₀v.unique_l I Z.1 vs
  subst s₀
  refine ⟨z,ZF.h_transitive_l I Z hK B bK z zB,(kq_pack_iff_l Z table (fn0_function_l kp fn) real).mpr pz,?_⟩
  rintro ⟨p,_,branch⟩
  have yes := read.mp ⟨p,(mh_branch_iff_l Z hw fs).mp branch⟩
  obtain_dep ⟨y,yB,truth⟩ := yes
  obtain_dep ⟨t,z,vt,zB,pz,read⟩ := child (Fin.cases y v) (Fin.cases yB vB)
  have con := kq_cons_make_l Z zero na ab vs vt vB yB
  have ft := fn0_function_l kp con.2.1
  have nw := num_mem_l Z.1 hw (show Num_d (n+1) b from ⟨a,na,ab⟩)
  have bθ := lim.1.transitive ω wθ b nw
  obtain_dep ⟨g,gK,gU⟩ := (mh_projection_hmem_l Z hw lim hK uK gs).mpr (read.mpr truth)
  exact_pack ⟨y,yB,t,kq_function_hmem_l Z hw lim wθ hK (ZF.h_ordinal_l I Z lim hK bθ) bK ft,
    z,ZF.h_transitive_l I Z hK B bK z zB,con,(kq_pack_iff_l Z table ft real).mpr pz,g,gK,gU⟩

/-- 目标中的父模板有内部正枝时，从搬运后的见证句取得真实绑定值，
    并用同一子模板的外部投影方程读出背景真值。 -/
theorem kq_witness_recover_l {n : Nat} {ω X c R A B C L J o a b P F T Q G U P' F' T' Q' G' U' : M.Domain}
    {φ : Rt_form_m (n+1)} (hw : M.IsOmega ω) (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (cX : M.mem C X) (ba : Baire_d I ω B)
    (reals : ∀ x, M.mem x X → (M.mem x C ↔ Fn0_d ω ω x)) (zero : Num_d 0 o) (na : Num_d n a)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (parent : Kq_template_d I ω A B P F T (.existsR φ)) (child : Kq_template_d I ω A B Q G U φ)
    (same : ∀ x, Tp_projection_d I ω ω P' F' T' x ↔ Tp_projection_d I ω ω P F T x)
    (same' : ∀ x, Tp_projection_d I ω ω Q' G' U' x ↔ Tp_projection_d I ω ω Q G U x)
    (cap : ∀ x, M.mem x X → Tp_projection_d I ω ω P' F' T' x → ∃ f, M.mem f X ∧ Mh_branch_d ω P' T' x f)
    (gs : Fseq_space_d I ω Q' G')
    (witness : Kq_witness_d X (fun i : Fin 11 => [ω,C,L,J,o,a,b,P',Q',T',U'].get i))
    (v : Fin n → M.Domain) (vX : ∀ i, M.mem (v i) X) (vB : ∀ i, M.mem (v i) B) :
    Rt_truth_d A B (.existsR φ) v → ∃ y, M.mem y X ∧ M.mem y B ∧ Rt_truth_d A B φ (Fin.cases y v) := by
  intro yes
  have vC i := (reals (v i) (vX i)).mpr (fn0_of_function_l kp ((ba.2 (v i)).mp (vB i)))
  have real r (rc : M.mem r C) := (reals r (tr C cX r rc)).mp rc
  obtain_dep ⟨s,sX,vs⟩ := kq_sequence_mem_l Z src tr kX v vX
  have fn := vs.function_l I kp na vC
  obtain_dep ⟨z,zX,pz,more⟩ := witness s sX (fn0_of_function_l kp fn)
  have packed := (kq_pack_iff_l Z table fn real).mp pz
  have enters := (same z).mpr ((parent.truth_l Z vB vs packed).mpr yes)
  obtain_dep ⟨y,yC,t,_,u,_,con,pack,f,_,hit⟩ := more (cap z zX enters)
  have yB := (ba.2 y).mpr (fn0_function_l kp (real y yC))
  have vt := kq_cons_read_l Z zero na vs con
  have pu := (kq_pack_iff_l Z table (fn0_function_l kp con.2.1) real).mp pack
  have value := (child.truth_l Z (Fin.cases yB vB) vt pu).mp ((same' u).mp ⟨f,(mh_branch_iff_l Z hw gs).mp hit⟩)
  exact ⟨y,tr C cX y yC,yB,value⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_TemplateWitness
