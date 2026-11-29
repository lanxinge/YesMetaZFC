import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateWitnessSyntax
import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSyntax

/-! # 量词见证命题来自真实的相邻模板 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- R 区返回的正树真值方程。每个参数列使用原来的 `Rs_pack_d` 载荷。 -/
def Kq_template_d (J : kpair_convention_l.Interpretation M) (ω A B P F T : M.Domain)
    {n : Nat} (φ : Rt_form_m n) : Prop :=
  ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) B) → ∃ s b, Wt_seq_d J v s ∧ M.mem b B ∧ Rs_pack_d J ω s b ∧
    (Tp_projection_d J ω ω P F T b ↔ Rt_truth_d A B φ v)

/-- 标准值列及其二值码唯一，故模板的真值方程适用于后来在任何模型中取得的同一载荷。 -/
theorem Kq_template_d.truth_l {n : Nat} {ω A B P F T s b : M.Domain} {φ : Rt_form_m n}
    (repr : Kq_template_d I ω A B P F T φ) {v : Fin n → M.Domain} (vB : ∀ i, M.mem (v i) B)
    (seq : Wt_seq_d I v s) (pack : Rs_pack_d I ω s b) :
    Tp_projection_d I ω ω P F T b ↔ Rt_truth_d A B φ v := by
  obtain ⟨t,z,ts,_,pz,truth⟩ := repr v vB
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
  obtain ⟨v,vs,vB⟩ := wt_seq_decode_l I kp na (fn0_function_l kp fn)
  obtain ⟨s₀,z,s₀v,zB,pz,read⟩ := parent v vB
  have eq := s₀v.unique_l I Z.1 vs
  subst s₀
  refine ⟨z,ZF.h_transitive_l I Z hK B bK z zB,(kq_pack_iff_l Z table (fn0_function_l kp fn) real).mpr pz,?_⟩
  rintro ⟨p,_,branch⟩
  have yes := read.mp ⟨p,(mh_branch_iff_l Z hw fs).mp branch⟩
  obtain ⟨y,yB,truth⟩ := yes
  obtain ⟨t,z,vt,zB,pz,read⟩ := child (Fin.cases y v) (Fin.cases yB vB)
  have con := kq_cons_make_l Z zero na ab vs vt vB yB
  have ft := fn0_function_l kp con.2.1
  have nw := num_mem_l Z.1 hw (show Num_d (n+1) b from ⟨a,na,ab⟩)
  have bθ := lim.1.transitive ω wθ b nw
  obtain ⟨g,gK,gU⟩ := (mh_projection_hmem_l Z hw lim hK uK gs).mpr (read.mpr truth)
  exact ⟨y,yB,t,kq_function_hmem_l Z hw lim wθ hK (ZF.h_ordinal_l I Z lim hK bθ) bK ft,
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
  obtain ⟨s,sX,vs⟩ := kq_sequence_mem_l Z src tr kX v vX
  have fn := vs.function_l I kp na vC
  obtain ⟨z,zX,pz,more⟩ := witness s sX (fn0_of_function_l kp fn)
  have packed := (kq_pack_iff_l Z table fn real).mp pz
  have enters := (same z).mpr ((parent.truth_l Z vB vs packed).mpr yes)
  obtain ⟨y,yC,t,_,u,_,con,pack,f,_,hit⟩ := more (cap z zX enters)
  have yB := (ba.2 y).mpr (fn0_function_l kp (real y yC))
  have vt := kq_cons_read_l Z zero na vs con
  have pu := (kq_pack_iff_l Z table (fn0_function_l kp con.2.1) real).mp pack
  have value := (child.truth_l Z (Fin.cases yB vB) vt pu).mp ((same' u).mp ⟨f,(mh_branch_iff_l Z hw gs).mp hit⟩)
  exact ⟨y,tr C cX y yC,yB,value⟩

end YesMetaZFC.SetTheory.Pmax
