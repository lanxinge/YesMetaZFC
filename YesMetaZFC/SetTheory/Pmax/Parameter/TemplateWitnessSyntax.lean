import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSequence
import YesMetaZFC.SetTheory.Pmax.Hull.InternalProjection

/-! # 从量词模板的正枝回收子模板的实际见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 参数依次为 ω、实数集、配对定义域和表、零、两个长度、两套字母和两棵正树。 -/
def Kq_witness_d (X : M.Domain) (v : Fin 11 → M.Domain) : Prop :=
  ∀ s, M.mem s X → Fn0_d (v 5) (v 1) s → ∃ b, M.mem b X ∧ Kq_pack_d (v 0) (v 1) (v 2) (v 3) (v 5) s b ∧
    ((∃ f, M.mem f X ∧ Mh_branch_d (v 0) (v 7) (v 9) b f) →
      ∃ y, M.mem y (v 1) ∧ ∃ t, M.mem t X ∧ ∃ z, M.mem z X ∧
        Kq_cons_d (v 1) (v 4) (v 5) (v 6) s y t ∧ Kq_pack_d (v 0) (v 1) (v 2) (v 3) (v 6) t z ∧
        ∃ f, M.mem f X ∧ Mh_branch_d (v 0) (v 8) (v 10) z f)

private def kq_witness_m : Formula 1 11 :=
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
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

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
    obtain ⟨b,pack,h⟩ := h ⟨s,sx⟩ fs
    refine ⟨b.val,b.property,pack,fun p => ?_⟩
    obtain ⟨y,yb,t,z,cons,pack',g⟩ := h p
    exact ⟨y.val,yb,t.val,t.property,z.val,z.property,cons,pack',g⟩
  · intro h s fs
    obtain ⟨b,bx,pack,h⟩ := h s.val s.property fs
    refine ⟨⟨b,bx⟩,pack,fun p => ?_⟩
    obtain ⟨y,yb,t,tx,z,zx,cons,pack',g⟩ := h p
    exact ⟨⟨y,tr (ρ.bound 1).val (ρ.bound 1).property y yb⟩,yb,⟨t,tx⟩,⟨z,zx⟩,cons,pack',g⟩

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
