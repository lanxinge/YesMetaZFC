import YesMetaZFC.SetTheory.LargeCardinal.Extender.WordIndex
open scoped YesMetaZFC.Tactic.Slim

/-! # 把有限列及测试的整列从一个施加源送到另一个
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d i y b A t p u v B Q i' K m K' : M.Domain}

variable {C D f U : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (sub : Ea_subset_d ω d X Y) (src : Ep_source_d I ω d K X R)
    (dst : Ep_source_d I ω d K' Y S) (od : M.IsOrdinal d)
include sub src dst od

/-- 以源内的一张有限列编号统一编码 d 与全部有限列之间的关系。
即使目标另选了编号，也能在目标中恢复这张原编号及其关系图。 -/
theoremₛ Ea_subset_d.word_relation_l (ax : M.mem A X)
    (bound : ∀ p, M.mem p A → ∃ i, M.mem i d ∧ ∃ t, M.mem t K ∧ KPair_d M p i t) :
    M.mem A Y := by
  haveₛ⟨c,m⟩ := src.code
  haveₛ⟨b,u⟩ := dst.code
  haveₛ⟨e,ex,idx⟩ := src.finite_index_l Z od
  have ey := sub.word_index_l Z src dst od ex idx
  have ky := sc_function_domain_mem_l Z dst.omega dst.transitive u dst.theory ey
    (fn0_of_function_l k idx.1)
  let φ : BinarySchema 3 := {code := closedₛ set! (y i K A e)
    ⟪∃ t ∈ K, ⌜rd_entry0_m⌝ₚ(i,t,A) ∧ ⌜rd_entry0_m⌝ₚ(t,y,e)⟫}
  haveₛ⟨Q,qx,rel,qs⟩ := sc_relation_source_l Z src.omega src.transitive m src.theory φ
    (by
      simp only [φ,schema_read]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
    envₛ[K,A,e] (by rowₛ [src.finite.mem_l,ax,ex]) src.cardinal_mem src.cardinal_mem
  have read i y : Rd_entry_d i y Q ↔ M.mem i d ∧ M.mem y d ∧
      ∃ t, M.mem t K ∧ Rd_entry_d i t A ∧ Rd_entry_d t y e := by
    simp only [qs,φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  have qy := sub.relation_l Z src dst qx (by
    intro p pq
    haveₛ⟨i,y,key⟩ := rel p pq
    obtain ⟨id',yd,_⟩ := (read _ _).mp ⟨p,key,pq⟩
    exact ⟨i,id',y,yd,key⟩)
  let ψ : BinarySchema 3 := {code := closedₛ set! (t i d Q e)
    ⟪∃ y ∈ d, ⌜rd_entry0_m⌝ₚ(i,y,Q) ∧ ⌜rd_entry0_m⌝ₚ(t,y,e)⟫}
  haveₛ⟨B,by',rb,bs⟩ := sc_relation_source_l Z dst.omega dst.transitive u dst.theory ψ
    (by
      simp only [ψ,schema_read]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
    envₛ[d,Q,e] (by rowₛ [dst.cardinal_mem,qy,ey]) dst.cardinal_mem ky
  have ra : M.IsSetRelation I A := by
    intro p pa
    haveₛ⟨i,_,t,_,key⟩ := bound _ pa
    exact ⟨i,t,key⟩
  suffices A = B from this.symm ▸ by'
  apply ra.eq_of_pairMember_iff Z.1 rb
  intro i t
  have dec : Rd_entry_d i t B ↔ M.mem i d ∧ M.mem t K ∧
      ∃ y, M.mem y d ∧ Rd_entry_d i y Q ∧ Rd_entry_d t y e := by
    simp only [bs,ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  change Rd_entry_d i t A ↔ Rd_entry_d i t B
  rw [dec]
  constructor
  · rintro ⟨p,key,pa⟩
    haveₛ⟨i',id',t',tk,key'⟩ := bound _ pa
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    haveₛ⟨y,yd,ty⟩ := idx.1.2.2 _ tk
    exact ⟨id',tk,y,yd,(read _ _).mpr ⟨id',yd,t,tk,⟨p,key,pa⟩,ty⟩,ty⟩
  rintro ⟨_,_,y,_,iy,ty⟩
  haveₛ⟨_,_,v,_,iv,vy⟩ := (read _ _).mp iy
  exact idx.2 _ _ _ vy ty ▸ iv

/-- 允许每一行是任意混合长度的测试，只要求行号取自 d。
单独搬运定义域，因而全空的行也会原样恢复。 -/
theoremₛ Ea_subset_d.rows_l (cd : M.MemberSubset C d)
    (fx : M.mem f X) (fn : Fn0_d C D f)
    (words : ∀ i A, Rd_entry_d i A f → M.MemberSubset A K) : M.mem f Y := by
  haveₛ⟨c,m⟩ := src.code
  haveₛ⟨b,u⟩ := dst.code
  have cx := sc_function_domain_mem_l Z src.omega src.transitive m src.theory fx fn
  have cy := sub.set_l Z src dst cx cd
  haveₛ⟨P,px,env⟩ := (src.algebra_l k).envelope_l fx
  let φ : BinarySchema 2 := {code := closedₛ set! (t i P f)
    ⟪∃ A ∈ P, ⌜rd_entry0_m⌝ₚ(i,A,f) ∧ t ∈ A⟫}
  haveₛ⟨Q,qx,rel,qs⟩ := sc_relation_source_l Z src.omega src.transitive m src.theory φ
    (by simp only [φ,schema_read]; exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))
    envₛ[P,f] (by rowₛ) cx src.finite.mem_l
  have read i t : Rd_entry_d i t Q ↔ M.mem i C ∧ M.mem t K ∧
      ∃ A, M.mem A P ∧ Rd_entry_d i A f ∧ M.mem t A := by
    simp only [qs,φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  have qy := sub.word_relation_l Z src dst od qx (by
    intro p pq
    haveₛ⟨i,t,key⟩ := rel p pq
    obtain ⟨ic,tk,_⟩ := (read _ _).mp ⟨p,key,pq⟩
    exact ⟨i,cd _ ic,t,tk,key⟩)
  have ky : M.mem K Y :=
    Z.1.eq_of_same_members K' K (fun t => (dst.finite_l k t).trans (src.finite_l k t).symm) ▸ dst.finite.mem_l
  let ψ : BinarySchema 1 := {code := closedₛ set! (t i Q) ⟪⌜rd_entry0_m⌝ₚ(i,t,Q)⟫}
  haveₛ⟨g,U,gy,_,fg,gs⟩ := sc_separation_function_l Z dst.omega dst.transitive u dst.theory ψ
    (by simp only [ψ,schema_read]; exact rd_entry0_delta_l ..) envₛ[Q] (by rowₛ) cy ky
  suffices f = g from this.symm ▸ gy
  apply fn.ext_l Z.1 fg
  intro i ic
  haveₛ⟨A,_,ia⟩ := fn.2.1 _ ic
  haveₛ⟨B,_,ib⟩ := fg.2.1 _ ic
  suffices A = B from ⟨A,ia,this.symm ▸ ib⟩
  apply Z.1.eq_of_same_members
  intro t
  have dec : ψ.denote envₛ[Q] i t ↔ Rd_entry_d i t Q := readₛ rd_entry0_sat_l Z.1 ..
  rw [gs _ _ ib,dec,read]
  constructor
  · intro ta
    have tk := words _ _ ia _ ta
    exact ⟨tk,ic,tk,A,(env _ _ ia).2,ia,ta⟩
  rintro ⟨_,_,_,B,_,ib',tb⟩
  exact (fn0_function_l k fn).1.2 _ _ _ ib' ia ▸ tb

end YesMetaZFC.SetTheory.LargeCardinal
