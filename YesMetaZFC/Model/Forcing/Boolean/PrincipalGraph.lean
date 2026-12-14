import YesMetaZFC.Model.Forcing.Boolean.RegularGeneric
import YesMetaZFC.Model.Forcing.Boolean.DenseExtension
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 主正则开集的实际函数图

在一个正则开区域 C 上，将条件映为其主正则开集。源载体就是 C；
所有图条目及其唯一性在原模型中构造，随后用于原条件序与布尔完备化的比较。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

set_predicate Rpr_d / rpr_m (B R z p A) in M using hZF :=
  ⟪ropen_sat_l(B, R, z, A) ∧ p ∈ A ∧ (∀ U, ropen_sat_l(B, R, z, U) → p ∈ U → A ⊆ U)⟫


include hZF

theoremₛ Rpr_d.unique_l {B R z p A D : M.Domain} (h : Rpr_d B R z p A) (k : Rpr_d B R z p D) : A = D :=
  hZF.1.eq_of_same_members A D (fun q => ⟨h.2.2 D k.1 k.2.1 q,k.2.2 A h.1 h.2.1 q⟩)

theoremₛ Rpr_d.dense_l {B R z p A q} (O : Cond_order_d M B R z)
    (h) (hq : M.mem q A) : Dense_d M B R z (fun r => Entry_d M r p R) q := by
  obtainₛ D, members := ⟪r ∈ B | Below_d(B, R, z, r, p)⟫
  have read r : M.mem r D ↔ Below_d M B R z r p :=
    (members r).trans ⟨And.right,fun hr => ⟨hr.1,hr⟩⟩
  obtain_dep ⟨U,regular,values⟩ := ropen_closure_l hZF O D
  have hp := h.1.1 p h.2.1
  have pu := (values p).mpr ⟨hp.1,hp.2,fun r hr => ⟨r,below_refl_l O hr.1 hr.2.1,(read r).mpr hr⟩⟩
  exact fun r hr => (((values q).mp (h.2.2 U regular pu q hq)).2.2 r hr).imp fun s hs =>
    ⟨hs.1,((read s).mp hs.2).2.2⟩

omit hZF in
theoremₛ Rpr_d.mono_l {B R z p q A D} (h) (k : Rpr_d B R z q D)
    (pq : Below_d M B R z p q) : M.MemberSubset A D :=
  h.2.2 D k.1 (k.1.2.1 q p (k.1.1 q k.2.1).1 pq k.2.1)

theoremₛ rpr_graph_l {B R z C K} (O) (cone : Ropen_d B R z C)
    (family : ∀ A, M.mem A K ↔ Ropen_d B R z A ∧ M.MemberSubset A C) :
    ∃ F, M.IsSetFunctionFromTo I F C K ∧ ∀ p A, Entry_d M p A F ↔ M.mem p C ∧ Rpr_d B R z p A := by
  obtainₛ F, fn, graph := ⟪p ∈ C ↦ A ∈ K | Rpr_d(B, R, z, p, A)⟫ using I
  case total => exact fun p hp => ropen_condition_l hZF O (cone.1 p hp).1 (cone.1 p hp).2
  case unique => exact fun _ _ _ _ ha hb => ha.unique_l hZF hb
  case bound => exact fun p A hp hA => (family A).mpr ⟨hA.1,hA.2.2 C cone hp⟩
  exact ⟨F,fn,graph⟩

end YesMetaZFC.Model.Forcing.Internal
