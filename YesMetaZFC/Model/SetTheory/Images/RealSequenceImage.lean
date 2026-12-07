import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequence

/-! # 实参数列的规范二值码沿成员满嵌入保持 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 目标中的正位所见的行、实数值和后继条目都回拉到原背景。 -/
theorem Rs_pack_d.image_l (z : M.Models ZF) (z' : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω B n s b : M.Domain} (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B)
    (seq : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) s n B)
    (pack : Rs_pack_d (kp_pair_l (ZF.modelsKP z)) ω s b) :
    Rs_pack_d (kp_pair_l (ZF.modelsKP z')) (e ω) (e s) (e b) := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let J := kp_pair_l (ZF.modelsKP z')
  have em {a x} : N.mem (e x) (e a) ↔ M.mem x a := image_member_l e ei ef
  have ed := image_entry_iff_l e ei ef (KP.exists_pair kp) z'.1
  have pull := @image_entry_pull_l M N kp z'.1 e ei ef
  have pair {i j k} (hi : M.mem i ω) (hj : M.mem j ω) :
      Oc_pair_d I i j k ↔ Oc_pair_d J (e i) (e j) (e k) := by
    refine ⟨oc_pair_image_l z z' e ei ef,fun h => ?_⟩
    have ow := space.1.isOrdinal kp
    obtain ⟨u,p⟩ := oc_pair_exists_l I z (ow.mem hi) (ow.mem hj)
    exact (ei (oc_pair_unique_l J z' (oc_pair_image_l z z' e ei ef p) h)) ▸ p
  have cell (i k : M.Domain) : Rs_cell_d I s i k ↔ Rs_cell_d J (e s) (e i) (e k) := by
    refine ⟨fun ⟨r,j,y,ir,jy,jyk⟩ => ⟨e r,e j,e y,(ed i r s).mp ir,(ed j y r).mp jy,
      oc_pair_image_l z z' e ei ef jyk⟩,?_⟩
    rintro ⟨r,j,y,ir,jy,jyk⟩
    obtain_dep ⟨i₀,r₀,ir₀,eq,rfl⟩ := pull ir
    have ei₀ := ei eq
    subst i₀
    obtain_dep ⟨j₀,y₀,jy₀,rfl,rfl⟩ := pull jy
    have fr := (space.2 r₀).mp (seq.output_mem_of_pairMember ir₀)
    exact_pack ⟨r₀,j₀,y₀,ir₀,jy₀,(pair (fr.input_mem_of_pairMember jy₀) (fr.output_mem_of_pairMember jy₀)).mpr jyk⟩
  have active k :
      (M.mem k ω ∧ ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ Oc_pair_d I i j k ∧ Rs_cell_d I s i j) ↔
      N.mem (e k) (e ω) ∧ ∃ i, N.mem i (e ω) ∧ ∃ j, N.mem j (e ω) ∧
        Oc_pair_d J i j (e k) ∧ Rs_cell_d J (e s) i j := by
    refine ⟨fun ⟨kw,i,iw,j,jw,p,read⟩ => ⟨em.mpr kw,e i,em.mpr iw,e j,em.mpr jw,
      (pair iw jw).mp p,(cell i j).mp read⟩,?_⟩
    rintro ⟨kw,i,iw,j,jw,p,read⟩
    obtain ⟨i₀,hi,rfl⟩ := (ef ω i).mp iw
    obtain ⟨j₀,hj,rfl⟩ := (ef ω j).mp jw
    exact_pack ⟨em.mp kw,i₀,hi,j₀,hj,(pair hi hj).mpr p,(cell i₀ j₀).mpr read⟩
  have succ {k v} : M.SuccessorOf v k ↔ N.SuccessorOf (e v) (e k) :=
    image_successor_iff_l kp z'.1 e ei ef
  refine ⟨(bc_binary_image_l e ei ef z.1 z'.1).mp pack.1,fun k => ⟨?_,?_⟩⟩
  · rintro ⟨v,step,kv⟩
    obtain_dep ⟨k,v,old,rfl,rfl⟩ := pull kv
    exact (active k).mp ((pack.2 k).mp ⟨v,succ.mpr step,old⟩)
  · intro h
    obtain ⟨k,_,rfl⟩ := (ef ω k).mp h.1
    obtain_dep ⟨v,sv,kv⟩ := (pack.2 k).mpr ((active k).mpr h)
    exact ⟨e v,succ.mp sv,(ed k v b).mp kv⟩

end YesMetaZFC.SetTheory.Descriptive
