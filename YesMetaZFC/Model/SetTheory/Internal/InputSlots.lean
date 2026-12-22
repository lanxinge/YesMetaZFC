import YesMetaZFC.Model.SetTheory.Internal.SigmaOnePrefix
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # 给每个输入保留一个独立的高槽

旧程序只读写 b 以下。令 V 将这些坐标单射到 [b,d)，则 d 仍是有限数，
第 d 槽留给默认参数。无需指定任何外部的自然数配对约定。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω c X Y A B D E F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n l f g h : M.Domain}

variable {d : M.Domain}
variable (e : Extensional M) in
set_predicate Sbc_slots_d / sbc_slots_m (b d V) in M using e :=
  ⟪(∀ i ∈ b, i ∈ d) ∧ Co_inj0_d(b,d,V) ∧
    ∀ i ∈ b, ∀ j ∈ d, rd_entry0_sat_l(i,j,V) → j ∉ b⟫

theoremₛ sbc_slots_delta_l {n} (b d V : Term n) : (sbc_slots_m b d V).IsDelta0 :=
  .conj (.forallMem _ (.mem ..)) (.conj (co_inj0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (.mem ..))))))

theoremₛ Sbc_slots_d.fresh_l (slots : Sbc_slots_d b d V) (edge : Rd_entry_d i j V) :
    M.mem i b ∧ M.mem j d ∧ ¬ M.mem j b := by
  balance [slots.2.1.1.bound_l, slots.2.2] via [slots.2.1.1.bound_l]

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ sbc_slots_l (hw : M.IsOmega ω) (bw : M.mem b ω) :
    ∃ d V, M.mem d ω ∧ Sbc_slots_d b d V := by
  have ow := hw.isOrdinal k
  suffices ∀ i, M.mem i ω → ∃ d V, M.mem d ω ∧ M.MemberSubset b d ∧ Co_inj0_d i d V ∧
      ∀ j, M.mem j i → ∀ a, M.mem a d → Rd_entry_d j a V → ¬ M.mem a b from this b bw
  apply hw.induction
  · obtainₛ D,read := ⟪i ∈ ω | ∃ d V, d ∈ ω ∧ b ⊆ d ∧ Co_inj0_d(i,d,V) ∧
      ∀ j ∈ i, ∀ a ∈ d, rd_entry0_sat_l(j,a,V) → a ∉ b⟫
    exact ⟨D,read⟩
  · intro e empty
    obtain_dep ⟨V,inj⟩ := ZF.exists_inclusionInjection Z I
      (show M.MemberSubset e b from fun j je => (empty _ je).elim)
    exact ⟨b,V,bw,fun _ h => h,(co_inj0_iff_l k).mpr inj,fun j je => (empty _ je).elim⟩
  · rintro i iw ⟨d,V,dw,bd,num,fresh⟩ j ij
    have inj := (co_inj0_iff_l k).mp num
    obtain_dep ⟨t,dt,tw⟩ := hw.1.2 d dw
    have sub : M.MemberSubset d t := fun a ad => (dt a).mpr (.inl ad)
    obtain_dep ⟨W,fn,read⟩ := Combinatorics.tr_append_l I k (ow.mem iw) ij
      (inj.1.mono_target_l I sub) dt.predecessor_mem
    refine ⟨t,W,tw,fun a ab => sub a (bd a ab),(co_inj0_iff_l k).mpr ⟨fn,?_⟩,?_⟩
    · intro a c x ax cx
      rcases (read a x).mp ax with old | ⟨rfl,rfl⟩
      · rcases (read c x).mp cx with also | ⟨rfl,rfl⟩
        · exact inj.2 a c x old also
        · exact (KP.mem_irrefl_d k _ (inj.1.output_mem_of_pairMember old)).elim
      · rcases (read c _).mp cx with old | ⟨rfl,_⟩
        · exact (KP.mem_irrefl_d k _ (inj.1.output_mem_of_pairMember old)).elim
        · rfl
    · intro a _ x _ ax xb
      rcases (read a x).mp ax with old | ⟨rfl,rfl⟩
      · exact fresh _ (inj.1.input_mem_of_pairMember old) _ (inj.1.output_mem_of_pairMember old) old xb
      · exact KP.mem_irrefl_d k _ (bd _ xb)

end YesMetaZFC.SetTheory.Internal
