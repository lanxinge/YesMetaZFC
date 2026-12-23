import YesMetaZFC.SetTheory.Ord.Code.Enumeration
import YesMetaZFC.SetTheory.Ord.FiniteParameterOrder
import YesMetaZFC.SetTheory.FunctionImage

/-! # 带末界的有限序数参数
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable {o : M.Domain}
variable {ω j P i x y a b δ n t h u v m Q s ξ C : M.Domain}

variable (k : M.Models KP) in
/-- 降序列出 P 后再读末界 a。允许末界等于参数最小位，
也允许空参数以 δ 作末界。零以外的任意序数都可作末界。 -/
set_predicate Ot_pair_d / ot_pair_m (ω δ P a) in M using k,k.1,(kp_pair_l k) :=
  ⟪(Finite_d(ω,P) ∧ P ⊆ δ ∧ ∀ i ∈ P, a ⊆ i) ∧
    KP.ord0_sat_l(a) ∧ (∃ i, i ∈ a) ∧ a ⊆ δ⟫

/-- 在 Q 的某一位 i 首次变小，或读完 Q 后在末界 b 处变小。
前一种情形允许直接在 i 结束，后一种要求加写的每一位都严格小于 b。 -/
set_predicate Ot_lt_d / ot_lt_m (P a Q b) in M :=
  ⟪(∃ i ∈ Q, i ∉ P ∧ a ⊆ i ∧ ∀ x ∈ P, x ∉ Q → x ∈ i) ∨
    (Q ⊆ P ∧ a ∈ b ∧ ∀ x ∈ P, x ∉ Q → x ∈ b)⟫

variable (k : M.Models KP) in
/-- 参数位 ξ 用典范配对码 (ξ,ξ)，末界 a 用 (a,0)。
同一序数的末界先于参数位，故真前缀优先。 -/
set_predicate Ot_word_d / ot_word_m (o P a C) in M using k,k.1,(kp_pair_l k) :=
  ⟪∀ t, t ∈ C ↔ (∃ x ∈ P, Oc_pair_d(x,x,t)) ∨ Oc_pair_d(a,o,t)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (empty : ∀ x, ¬ M.mem x o)
include Z

/-- 两个码都以首坐标为最大值，故只需按首坐标、次坐标依次比较。 -/
theoremₛ ot_order_l (ia : i = a ∨ M.mem i a) (jb : j = b ∨ M.mem j b)
    (left : Oc_pair_d I a i s) (right : Oc_pair_d I b j t) :
    M.mem s t ↔ M.mem a b ∨ (a = b ∧ M.mem i j) := by
  haveₛ⟨u,ai⟩ := I.total a i
  haveₛ⟨v,bj⟩ := I.total b j
  refine (oc_pair_order_l Z ai bj left right).trans ⟨?_,?_⟩
  · rintro ⟨_,_,_,_,x,y,tag,key,m,n,lt⟩
    obtain ⟨rfl,rfl⟩ := I.injective ai tag
    obtain ⟨rfl,rfl⟩ := I.injective bj key
    have first : x = a := m.elim And.left fun h => h.1.trans
      (ia.resolve_right fun ia => KP.mem_irrefl_d k _ ((oc_pair_types_l I Z left).1.transitive _ ia _ h.2))
    have second : y = b := n.elim And.left fun h => h.1.trans
      (jb.resolve_right fun jb => KP.mem_irrefl_d k _ ((oc_pair_types_l I Z right).1.transitive _ jb _ h.2))
    subst x y
    exact lt.elim Or.inl fun h => h.2
  intro lt
  exact ⟨a,i,b,j,a,b,ai,bj,.inl ⟨rfl,ia⟩,.inl ⟨rfl,jb⟩,lt.elim Or.inl fun h => .inr ⟨h.1,.inr h⟩⟩

include empty

theoremₛ Ot_pair_d.nonzero_l (ok : Ot_pair_d k ω δ P a) : M.mem o a :=
  ok.2.1.empty_mem_of_nonempty k ok.2.2.1 empty

theoremₛ Ot_pair_d.high_l (ok : Ot_pair_d k ω δ P a) (xp : M.mem x P) : M.mem o x :=
  ok.1.2.2 x xp o (ok.nonzero_l Z empty)

end YesMetaZFC.SetTheory
