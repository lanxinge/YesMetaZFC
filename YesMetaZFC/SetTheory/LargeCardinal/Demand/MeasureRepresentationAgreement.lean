import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeDisjoint

/-! # 两份实际互补表示在外模型中的解释一致性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "J" => kp_pair_l (ZF.modelsKP ZN)

include ei ef in
/-- 两份地面正投影相同时，交叉正负树的地面秩把同一性保持到有覆盖的外模型。
    四棵树的支撑字母表可以各不相同。 -/
theorem rq_projection_equal_image_l {ω A P Q U V X Y X' Y' F H F' H' T S T' S' : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (dc : Dc_d I ω)
    (px : M.IsCartesianProduct I X A P) (py : M.IsCartesianProduct I Y A Q)
    (px' : M.IsCartesianProduct I X' A U) (py' : M.IsCartesianProduct I Y' A V)
    (wx : Fseq_space_d I ω X F) (wy : Fseq_space_d I ω Y H)
    (wx' : Fseq_space_d I ω X' F') (wy' : Fseq_space_d I ω Y' H')
    (t : Tree_d F T) (s : Tree_d H S) (t' : Tree_d F' T') (s' : Tree_d H' S')
    (same : ∀ x, Fn0_d ω A x →
      (Tp_projection_d I ω A X F T x ↔ Tp_projection_d I ω A X' F' T' x))
    (neg : ∀ x, Fn0_d ω A x → (Tp_projection_d I ω A Y H S x ↔ ¬ Tp_projection_d I ω A X F T x))
    (neg' : ∀ x, Fn0_d ω A x → (Tp_projection_d I ω A Y' H' S' x ↔ ¬ Tp_projection_d I ω A X' F' T' x))
    (cover : ∀ x, Fn0_d (e ω) (e A) x →
      (Tp_projection_d J (e ω) (e A) (e X) (e F) (e T) x ∨ Tp_projection_d J (e ω) (e A) (e Y) (e H) (e S) x))
    (cover' : ∀ x, Fn0_d (e ω) (e A) x →
      (Tp_projection_d J (e ω) (e A) (e X') (e F') (e T') x ∨ Tp_projection_d J (e ω) (e A) (e Y') (e H') (e S') x)) :
    ∀ x, Tp_projection_d J (e ω) (e A) (e X) (e F) (e T) x ↔
      Tp_projection_d J (e ω) (e A) (e X') (e F') (e T') x := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have forward := tp_disjoint_image_l Z ZN e ei ef hw hw' dc px py' wx wy' t s' (fun x hx hy => by
    have fx := fn0_of_function_l kp (hx.elim fun _ h => h.2.2.1)
    exact (neg' x fx).mp hy ((same x fx).mp hx))
  have back := tp_disjoint_image_l Z ZN e ei ef hw hw' dc px' py wx' wy t' s (fun x hx hy => by
    have fx := fn0_of_function_l kp (hx.elim fun _ h => h.2.2.1)
    exact (neg x fx).mp hy ((same x fx).mpr hx))
  intro x
  constructor
  · intro hx
    have fx := fn0_of_function_l kn (hx.elim fun _ h => h.2.2.1)
    exact (cover' x fx).elim id (fun hy => (forward x hx hy).elim)
  · intro hx
    have fx := fn0_of_function_l kn (hx.elim fun _ h => h.2.2.1)
    exact (cover x fx).elim id (fun hy => (back x hx hy).elim)

end YesMetaZFC.SetTheory.LargeCardinal
