import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Closure
import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.CumulativeClosure

/-! # 极限秩层的 rudimentary 闭性

先把运算的实参界在同一较早秩层。取子集和投影不提高这个界，只有配对、
三元组及纤维族需要再取有限次秩后继。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 任意已有极限秩层包含有限基中的全部实际输出。 -/
theorem rd_v_limit_closed_l (Z : M.Models ZF) {δ V : M.Domain} (hd : M.IsLimitOrdinal δ)
    (hv : V_d (kp_pair_l (ZF.modelsKP Z)) δ V) : Rd_closed_d V := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  intro f x y z hx hy hz t val
  obtain_dep ⟨γ, W, gd, hw, bound⟩ := ZF.v_list_bound_l I Z hv hd [x, y, z] (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with e | e | e
    · exact e.symm ▸ hx
    · exact e.symm ▸ hy
    · exact e.symm ▸ hz)
  have tx := bound x (by simp)
  have ty := bound y (by simp)
  have tr := v_transitive_l I hw
  have put {s} (inc : M.MemberSubset s W) : M.mem s V :=
    (ZF.v_unfold_l I Z hv s).mpr ⟨γ, W, gd, hw, inc⟩
  have triples {T : M.Domain} (entry : ∀ t, M.mem t T → ∃ a b c, M.mem a W ∧ M.mem b W ∧ M.mem c W ∧
      Rd_triple_d t a b c) : M.mem T V := by
    have wV := ZF.v_mem_l I Z hw hv gd
    obtain ⟨P, hp⟩ := ZF.exists_cartesianProduct Z I W W
    have pV := ZF.v_product_mem_l I Z hv hd wV wV hp
    obtain ⟨Q, hq⟩ := ZF.exists_cartesianProduct Z I W P
    refine v_subset_mem_l I hv (ZF.v_product_mem_l I Z hv hd wV pV hq) fun t ht => ?_
    obtain_dep ⟨a, b, c, ha, hb, hc, p, pair, tag⟩ := entry t ht
    exact (hq t).mpr ⟨a, ha, p, (hp p).mpr ⟨b, hb, c, hc, pair⟩, tag⟩
  cases f with
  | pair => exact put fun a ha => ((val a).mp ha).elim (fun e => e.symm ▸ tx) (fun e => e.symm ▸ ty)
  | diff => exact put fun a ha => tr x tx a ((val a).mp ha).1
  | prod =>
    apply v_relation_mem_l I hv hd (ZF.v_mem_l I Z hw hv gd)
    intro p hp
    obtain_dep ⟨a, b, ha, hb, h⟩ := (val p).mp hp
    exact ⟨a, tr x tx a ha, b, tr y ty b hb, h⟩
  | mid =>
    apply triples
    intro p hp
    obtain_dep ⟨a, b, c, hb, rel, h⟩ := (val p).mp hp
    obtain ⟨ac, cc⟩ := rd_entry_transitive_l tr ty rel
    exact ⟨a, b, c, ac, tr x tx b hb, cc, h⟩
  | last =>
    apply triples
    intro p hp
    obtain_dep ⟨a, b, c, hc, rel, h⟩ := (val p).mp hp
    obtain ⟨ac, bc⟩ := rd_entry_transitive_l tr ty rel
    exact ⟨a, b, c, ac, bc, tr x tx c hc, h⟩
  | union =>
    exact put fun a ha => ((val a).mp ha).elim fun b h => tr b (tr x tx b h.1) a h.2
  | range =>
    exact put fun a ha => ((val a).mp ha).elim fun b h => (rd_entry_transitive_l tr tx h).2
  | mem =>
    apply v_relation_mem_l I hv hd (ZF.v_mem_l I Z hw hv gd)
    intro p hp
    obtain_dep ⟨a, b, ha, hb, _, h⟩ := (val p).mp hp
    exact ⟨a, tr x tx a ha, b, tr x tx b hb, h⟩
  | fibers => exact ZF.v_fibers_mem_l I Z hv hd hx val
  | opair =>
    obtain ⟨p, hp⟩ := I.total x y
    exact rd_fun_unique_l Z.1 (rd_opair_value_l Z.1 hp) val ▸ ZF.v_kpair_mem_l Z hd hv hx hy hp
  | triple =>
    obtain ⟨p, hp⟩ := I.total y z
    obtain ⟨q, hq⟩ := I.total x p
    have qV := ZF.v_kpair_mem_l Z hd hv hx (ZF.v_kpair_mem_l Z hd hv hy hz hp) hq
    exact rd_fun_unique_l Z.1 (rd_triple_value_l Z.1 ⟨p, hp, hq⟩) val ▸ qV
  | adj =>
    obtain ⟨p, hp⟩ := I.total y z
    obtain ⟨q, hq⟩ := KP.exists_pair k x p
    have qV := ZF.v_doubleton_mem_l Z I hd hv hx (ZF.v_kpair_mem_l Z hd hv hy hz hp) hq
    exact rd_fun_unique_l Z.1 (rd_adj_value_l Z.1 hp hq) val ▸ qV
  | fiber => exact put fun a ha => (rd_entry_transitive_l tr tx ((val a).mp ha)).1

end YesMetaZFC.SetTheory.InnerModel
