import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
open scoped YesMetaZFC.Tactic.Slim

/-! # 从测度图读回支撑长度
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R d i a A z t D F p C L U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (src : Ep_source_d I ω d K X R)
include src

/-- 读出列族中出现过的全部坐标值。覆盖只需一项列，空列也可保留。 -/
theoremₛ Ep_source_d.coordinates_l (dx : M.mem D X)
    (bound : ∀ t i a, M.mem t D → Rd_entry_d i a t → M.mem a L)
    (cover : ∀ a, M.mem a L → ∃ t i, M.mem t D ∧ M.mem i ω ∧ Rd_entry_d i a t) :
    M.mem L X := by
  haveₛ⟨c,m⟩ := src.code
  haveₛ⟨U,ux,us⟩ := (src.algebra_l k).union D dx
  haveₛ⟨C,cx,coords⟩ := (src.algebra_l k).envelope_l ux
  let φ : UnarySchema 2 := {code := closedₛ set! (a U ω)
    ⟪∃ p ∈ U, ∃ i ∈ ω, ⌜kpair0_m⌝ₚ(p,i,a)⟫}
  haveₛ⟨A,ax,spec⟩ := sc_separate_source_l I Z src.omega src.transitive m src.theory φ
    (by simp only [φ,schema_read]; exact .existsMem _ (.existsMem _ (kpair0_delta_l ..)))
    envₛ[U,ω] (by rowₛ [ux,src.omega_mem]) cx
  suffices A = L from this ▸ ax
  apply Z.1.eq_of_same_members
  intro a
  have read : M.mem a A ↔ M.mem a C ∧ ∃ p, M.mem p U ∧ ∃ i, M.mem i ω ∧ KPair_d M p i a := by
    simp only [spec,φ,schema_eval,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  rw [read]
  constructor
  · rintro ⟨_,p,pu,i,_,key⟩
    haveₛ⟨t,td,pt⟩ := (us _).mp pu
    exact bound _ _ _ td ⟨p,key,pt⟩
  intro al
  haveₛ⟨t,i,td,iw,p,key,pt⟩ := cover _ al
  have pu := (us _).mpr ⟨t,td,pt⟩
  exact ⟨(coords _ _ ⟨p,key,pu⟩).2,p,pu,i,iw,key⟩

/-- 施加源只要含有测度图就能找回长度。图的定义域给出全部有限支撑。 -/
theoremₛ Em_source_d.length_l (family : Em_source_d ω d L Y F) (fx : M.mem F X) :
    M.mem L X := by
  haveₛ⟨c,m⟩ := src.code
  haveₛ⟨C,cx,coords⟩ := (src.algebra_l k).envelope_l fx
  let φ : UnarySchema 2 := {code := closedₛ set! (t C F) ⟪∃ U ∈ C, ⌜rd_entry0_m⌝ₚ(t,U,F)⟫}
  haveₛ⟨D,dx,spec⟩ := sc_separate_source_l I Z src.omega src.transitive m src.theory φ
    (by simp only [φ,schema_read]; exact .existsMem _ (rd_entry0_delta_l ..)) envₛ[C,F] (by rowₛ) cx
  have read t : M.mem t D ↔ M.mem t C ∧ ∃ U, M.mem U C ∧ Rd_entry_d t U F := by
    simp only [spec,φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  apply src.coordinates_l Z dx
  · intro t i a td ia
    haveₛ⟨_,U,_,tu⟩ := (read t).mp td
    haveₛ⟨_,_,_,fn,_⟩ := family.measure t U tu
    exact (fn.bound_l ia).2
  intro a al
  haveₛ⟨z,_,zw⟩ := src.omega.1.1
  haveₛ⟨o,so,ow⟩ := src.omega.1.2 z zw
  obtainₛ t, fn, vals := ⟪o ↦ a⟫ using I via al
  haveₛ⟨U,tu⟩ := family.total _ t ow (fn0_of_function_l k fn)
  obtain ⟨tc,uc⟩ := coords _ _ tu
  exact ⟨t,z,(read _).mpr ⟨tc,U,uc,tu⟩,zw,(vals _ _).mpr ⟨so.predecessor_mem,rfl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
