import YesMetaZFC.SetTheory.LargeCardinal.Extender.WordSequence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.PresentationAgreement
open scoped YesMetaZFC.Tactic.Slim

/-! # 沿小传递集的枚举搬运整张有限列表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f g i x a b A n h D p u v B C : M.Domain}
variable {T W K m K' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (sub : Ea_subset_d ω d X Y) (src : Ep_source_d I ω d K X R)
    (dst : Ep_source_d I ω d K' Y S) (od : M.IsOrdinal d)
include sub src dst od

/-- 行号可以来自任意由 d 满射覆盖的传递集。先按原枚举重排行，
再把枚举和各行一起还原。无需假设目标预先含有函数的定义域。 -/
theoremₛ Ea_subset_d.indexed_rows_l (tt : M.TransitiveSet T) (tx : M.mem T X)
    (ex : M.mem e X) (fe : Fn0_d d T e) (onto : ∀ x, M.mem x T → ∃ i, Rd_entry_d i x e)
    (at' : M.MemberSubset A T) (fx : M.mem f X) (fn : Fn0_d A B f)
    (bound : ∀ a v, Rd_entry_d a v f → M.MemberSubset v K) : M.mem f Y := by
  haveₛ⟨c,m⟩ := src.code
  haveₛ⟨b,n⟩ := dst.code
  obtain ⟨ty,ey⟩ := sub.presentation_l Z src dst tt tx ex fe onto
  haveₛ⟨D,dx,env⟩ := (src.algebra_l k).envelope_l fx
  let φ : BinarySchema 3 := {code := closedₛ set! (v i T e f)
    ⟪∃ a ∈ T, ⌜rd_entry0_m⌝ₚ(i,a,e) ∧ ⌜rd_entry0_m⌝ₚ(a,v,f)⟫}
  haveₛ⟨g,gx,rel,gs⟩ := sc_relation_source_l Z src.omega src.transitive m src.theory φ
    (by simp only [φ,schema_read]; exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
    envₛ[T,e,f] (by rowₛ) src.cardinal_mem dx
  have read i v : Rd_entry_d i v g ↔ ∃ a, Rd_entry_d i a e ∧ Rd_entry_d a v f := by
    have row : Rd_entry_d i v g ↔ M.mem i d ∧ M.mem v D ∧
        ∃ a, M.mem a T ∧ Rd_entry_d i a e ∧ Rd_entry_d a v f := by
      simp only [gs,φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
        rd_entry0_sat_l Z.1]
      rfl
    exact row.trans ⟨fun ⟨_,_,a,_,ia,av⟩ => ⟨a,ia,av⟩,fun ⟨a,ia,av⟩ =>
      ⟨(fe.bound_l ia).1,(env _ _ av).2,a,(fe.bound_l ia).2,ia,av⟩⟩
  letₛ C := ⟪i ∈ d | ∃ a ∈ A, rd_entry0_sat_l(i,a,e)⟫ with cs
  have fg : Fn0_d C B g := by
    refine ⟨?_,?_,?_⟩
    · intro p pg
      haveₛ⟨i,v,key⟩ := rel p pg
      haveₛ⟨a,ia,av⟩ := (read _ _).mp ⟨p,key,pg⟩
      exact ⟨i,(cs _).mpr ⟨(fe.bound_l ia).1,a,(fn.bound_l av).1,ia⟩,v,(fn.bound_l av).2,key⟩
    · intro i ic
      haveₛ⟨_,a,aa,ia⟩ := (cs _).mp ic
      haveₛ⟨v,vb,av⟩ := fn.2.1 _ aa
      exact ⟨v,vb,(read _ _).mpr ⟨a,ia,av⟩⟩
    intro i _ u _ v _ iu iv
    haveₛ⟨a,ia,au⟩ := (read _ _).mp iu
    haveₛ⟨x,ix,xv⟩ := (read _ _).mp iv
    obtain rfl := (fn0_function_l k fe).1.2 _ _ _ ia ix
    exact (fn0_function_l k fn).1.2 _ _ _ au xv
  have gy := sub.rows_l Z src dst od (fun _ ic => ((cs _).mp ic).1) gx fg (by
    intro i v iv
    haveₛ⟨a,_,av⟩ := (read _ _).mp iv
    exact bound _ _ av)
  haveₛ⟨W,wy,range⟩ := (dst.algebra_l k).envelope_l gy
  let ψ : BinarySchema 3 := {code := closedₛ set! (v a d e g)
    ⟪∃ i ∈ d, ⌜rd_entry0_m⌝ₚ(i,a,e) ∧ ⌜rd_entry0_m⌝ₚ(i,v,g)⟫}
  haveₛ⟨h,hy,rh,hs⟩ := sc_relation_source_l Z dst.omega dst.transitive n dst.theory ψ
    (by simp only [ψ,schema_read]; exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
    envₛ[d,e,g] (by rowₛ [dst.cardinal_mem,ey,gy]) ty wy
  suffices f = h from this.symm ▸ hy
  apply (fn0_function_l k fn).1.1.eq_of_pairMember_iff Z.1 rh
  intro x v
  have dec : Rd_entry_d x v h ↔ M.mem x T ∧ M.mem v W ∧
      ∃ i, M.mem i d ∧ Rd_entry_d i x e ∧ Rd_entry_d i v g := by
    simp only [hs,ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  change Rd_entry_d x v f ↔ Rd_entry_d x v h
  rw [dec]
  constructor
  · intro xv
    have xt := at' _ (fn.bound_l xv).1
    haveₛ⟨i,ix⟩ := onto _ xt
    have iv := (read _ _).mpr ⟨x,ix,xv⟩
    exact ⟨xt,(range _ _ iv).2,i,(fe.bound_l ix).1,ix,iv⟩
  rintro ⟨_,_,i,_,ix,iv⟩
  haveₛ⟨a,ia,av⟩ := (read _ _).mp iv
  exact (fn0_function_l k fe).1.2 _ _ _ ia ix ▸ av

end YesMetaZFC.SetTheory.LargeCardinal
