import YesMetaZFC.SetTheory.Ord.GapShift
import YesMetaZFC.SetTheory.Ideal.ClubLimits

/-! # 移位封闭的闭无界集与累积点
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {ω κ C D a b f i j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

/-- 从 C 的一点跳到另一点，余段内的 C 成员也恰好相互对应。 -/
set_predicate Oc_shift_d / oc_shift_m[𝒞] (κ C) in M using I :=
  ⟪Oc_club_d(κ,C) ∧ ∀ a ∈ C, ∀ b ∈ C, ∀ f, Ot_shift_d(κ,a,b,f) →
    ∀ i j, Formula.satisfies_orderedPairMem_iff(i,j,f) → (i ∈ C ↔ j ∈ C)⟫

set_predicate Oc_derivative_d / oc_derivative_m (κ C D) in M :=
  ⟪∀ i, i ∈ D ↔ i ∈ κ ∧ Oc_acc_d(C,i)⟫

theoremₛ oc_shift_all_l (lim : M.IsLimitOrdinal κ) : Oc_shift_d I κ κ :=
  ⟨oc_self_club_l lim, fun _ _ _ _ _ s _ _ ij =>
    iff_of_true ((s.map_l I).input_mem_of_pairMember ij) ((s.map_l I).output_mem_of_pairMember ij)⟩

namespace Oc_shift_d
variable (c : Oc_shift_d I κ C) (ok : M.IsOrdinal κ)
include Z c ok

theoremₛ acc_l (ac : M.mem a C) (bc : M.mem b C) (s : Ot_shift_d I κ a b f)
    (ij : M.PairMember I i j f) (ai : M.mem a i) : Oc_acc_d C i ↔ Oc_acc_d C j := by
  have fn := s.map_l I
  have oj := ok.mem (fn.output_mem_of_pairMember ij)
  have bj := (s.order_l I (s.move_l I) ij).mp ai
  have tr := c.2 a ac b bc f s
  constructor
  · intro h
    refine ⟨⟨b,bj,bc⟩,fun y yj => ?_⟩
    rcases oj.compare_eq_l Z.1 yj bj with eq | lt | gt
    · obtain_dep ⟨x,xi,ax,xc⟩ := h.2 a ai
      obtain_dep ⟨z,_,xz⟩ := fn.2.2 x (ok.transitive i (fn.input_mem_of_pairMember ij) x xi)
      balance [s.order_l, eq.symm, s.move_l]
    · balance via []
    · obtain_dep ⟨x,xy⟩ := s.onto_l I (ok.transitive j (fn.output_mem_of_pairMember ij) y yj) gt
      obtain_dep ⟨t,ti,xt,tc⟩ := h.2 x ((s.order_l I xy ij).mpr yj)
      obtain_dep ⟨z,_,tz⟩ := fn.2.2 t (ok.transitive i (fn.input_mem_of_pairMember ij) t ti)
      balance [s.order_l]
  · intro h
    refine ⟨⟨a,ai,ac⟩,fun x xi => ?_⟩
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x (ok.transitive i (fn.input_mem_of_pairMember ij) x xi)
    have yj := (s.order_l I xy ij).mp xi
    rcases oj.compare_eq_l Z.1 yj bj with eq | lt | gt
    · obtain_dep ⟨z,zj,bz,zc⟩ := h.2 b bj
      obtain_dep ⟨t,tz⟩ := s.onto_l I (ok.transitive j (fn.output_mem_of_pairMember ij) z zj) bz
      balance [s.order_l, eq.symm]
    · balance [s.order_l, s.move_l]
    · obtain_dep ⟨z,zj,yz,zc⟩ := h.2 y yj
      obtain_dep ⟨t,tz⟩ := s.onto_l I (ok.transitive j (fn.output_mem_of_pairMember ij) z zj)
        ((oj.mem zj).transitive y yz b gt)
      balance [s.order_l]

omit ok in
theoremₛ derivative_l (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ) :
    ∃ D, Oc_derivative_d κ C D ∧ M.MemberSubset D C ∧ Oc_shift_d I κ D := by
  have ok := reg.isCardinal.1
  obtainₛ D, read := ⟪i ∈ κ | Oc_acc_d(C,i)⟫
  have sub : M.MemberSubset D C := fun i id' => c.1.1.2 i ((read i).mp id').1 ((read i).mp id').2
  refine ⟨D,read,sub,⟨⟨fun i id' => ((read i).mp id').1,?_⟩,?_⟩,?_⟩
  · intro i ik acc
    refine (read i).mpr ⟨ik,acc.1.imp fun _ h => h.imp_right (sub _),fun x xi => ?_⟩
    obtain_dep ⟨y,yi,xy,yd⟩ := acc.2 x xi
    balance via []
  · intro x xk
    obtain_dep ⟨i,ik,xi,acc,_⟩ := oc_common_acc_l I Z hw wk reg c.1.1.1 c.1.1.1 c.1.2 c.1.2 xk
    balance via []
  · intro a ad b bd f s i j ij
    have fn := s.map_l I
    chaseₛ as ik : M.mem i κ
    rcases ok.compare_eq_l Z.1 ik ((read a).mp ad).1 with eq | lt | gt
    · have jb := fn.1.2 a j b (eq ▸ ij) (s.move_l I)
      balance [iff_of_true]
    · balance [fn.1.2, s.fix_l]
    · balance [c.acc_l]

end Oc_shift_d

end YesMetaZFC.SetTheory.Ideal
