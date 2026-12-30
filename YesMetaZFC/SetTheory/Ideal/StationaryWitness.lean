import YesMetaZFC.SetTheory.Ideal.Nonstationary

/-! # 可定义的退降关系在平稳子集上有共同见证 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable {ω S d f x h D J T θ y η : M.Domain}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 在每个点可有多份见证。对一个内部公式选择见证，然后压低到
同一平稳集上的固定值，所得集合仍可作后续的分离与压低。 -/
theoremₛ Oc_stationary_d.witness_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (stat : Oc_stationary_d θ S)
    {d : Nat} (φ : BinarySchema d) (η : Env M d)
    (hit : ∀ x, M.mem x S → ∃ y, M.mem y D ∧ φ.denote η x y)
    (low : ∀ x y, M.mem x S → M.mem y D → φ.denote η x y → M.mem y x) :
    ∃ y T, M.mem y D ∧ Oc_stationary_d θ T ∧ M.MemberSubset T S ∧
      ∀ x, M.mem x T → φ.denote η x y := by
  haveₛ⟨f,fn,choose⟩ := ZFC.uniformize_formula_l I C φ η hit
  haveₛ⟨J,ideal⟩ := ns_ideal_exists_l Z θ
  have normal := ns_normal_l I C hw wt reg ideal
  have down x y (xy : Rd_entry_d x y f) := low x y (fn.input_mem_of_pairMember xy)
    (fn.output_mem_of_pairMember xy) (choose x y xy)
  have code : Fn0_d S θ f := (fn0_of_function_l k fn).retarget_l fun x y xy =>
    reg.isCardinal.1.transitive _ (stat.1 _ (fn.input_mem_of_pairMember xy)) _ (down x y xy)
  haveₛ⟨y,T,_,pos,part⟩ := normal S f ((ns_pos_iff_stationary_l ideal S).mpr stat)
    code (fun x y _ => down x y)
  have st := (ns_pos_iff_stationary_l ideal T).mp pos
  haveₛ⟨x,xt,_⟩ := st.2 θ (oc_self_club_l reg.isLimitOrdinal)
  exact ⟨y,T,fn.output_mem_of_pairMember ((part x).mp xt).2,st,
    fun _ h => ((part _).mp h).1,fun _ h => choose _ _ ((part _).mp h).2⟩

end YesMetaZFC.SetTheory.Ideal
