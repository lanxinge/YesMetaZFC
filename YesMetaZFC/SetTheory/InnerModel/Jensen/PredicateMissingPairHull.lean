import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterRemove

/-! # 坚实的生成参数由最早缺失对的高部恢复
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d P i r A n t h D q p α B Q W ζ ρ θ : M.Domain}
variable {K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (wx : M.mem ω X)
    (lev : Rth_level_d k ω c X θ n D ρ) (first : Rmp_first_d k ω θ D h Q ζ)
include Z hw oa lx ht hs wx lev first

/-- 在 r 上由高参数 P 单值生成，且每个高位有其整表。
最早缺失对的高部必为 P，末界位于本行投射与 r 之间；
完整的最早参数 Q 仍能和 r 以下序数一起生成源。 -/
theoremₛ Rmp_first_d.generated_l {g : Ru_kind M} (low : g.low X)
    (row : Ru_row_d k ω c X θ D g) (lim : M.IsLimitOrdinal r) (bound : M.MemberSubset r θ)
    (hp : Rp_param_d k ω θ r P) (solid : Rp_solid_d D P h) (hx : M.mem h X)
    (tag : KPair_d M p P h) (key : KPair_d M q Q h) (gen : Rp_gen_d ω r hs g p) :
    Rmp_high_d r Q P ∧ M.MemberSubset ρ ζ ∧ M.MemberSubset ζ r ∧
      M.mem q X ∧ Rp_gen_d ω r hs g q := by
  have tx : M.MemberSubset θ X := fun _ h => ((ht _).mp h).1
  have rx : M.MemberSubset r X := fun _ h => tx _ (bound _ h)
  have valid : Rmp_valid_d k ω θ P r := ⟨⟨hp,lim.1,lim.2.1,bound⟩,hw.subset_limitOrdinal k lim⟩
  have miss := gen.no_data_l Z hw oa lx hs low row lim tag rx
  haveₛ⟨high,zr⟩ := first.prefix_l Z hw oa lx ht hs wx lev valid solid miss
  have cl := (ja_value_closed_l K oa lx).1
  have fin := first.1.1.1.1
  have Qx := rd_finite_mem_l Z hw cl hx fin fun _ t => tx _ (first.1.1.1.2.1 _ t)
  have qx := cl .opair Q h Q Qx hx Qx q (rd_opair_value_l Z.1 key)
  exact ⟨high,first.lower_l Z hw oa lx ht wx lev hx,zr,qx,
    gen.include_low_l Z hw oa lx hs lim rx fin high tag key qx⟩

omit hw oa lx ht hs wx lev in
/-- 末界恰为生成界时不再有额外低位。 -/
theoremₛ Rmp_first_d.exact_l (high : Rmp_high_d r Q P)
    (rz : M.MemberSubset r ζ) (zr : M.MemberSubset ζ r) : Q = P ∧ ζ = r := by
  have eq := Z.1.eq_of_same_members ζ r fun i => ⟨zr i,rz i⟩
  refine ⟨Z.1.eq_of_same_members Q P fun i => Iff.trans ?_ (high i).symm,eq⟩
  exact (and_iff_left_of_imp fun iq ir => KP.mem_irrefl_d k _ (first.1.1.1.2.2 _ iq _ (rz _ ir))).symm

/-- 若临界点这一目标元素已在最早参数的低壳之外，
任何更小的极限界也都不可能有坚实的生成参数。 -/
theoremₛ Rmp_first_d.no_generator_l {g : Ru_kind M} (low : g.low X)
    (row : Ru_row_d k ω c X θ D g) (hx : M.mem h X) (key : KPair_d M q Q h)
    (dx : M.mem d X) (od : M.IsOrdinal d) (out : ¬ Rp_term_d ω d hs g q d)
    (lim : M.IsLimitOrdinal r) (rd : M.MemberSubset r d)
    (hp : Rp_param_d k ω θ r P) (solid : Rp_solid_d D P h) (tag : KPair_d M p P h) :
    ¬ Rp_gen_d ω r hs g p := by
  intro gen
  have dt := (ht _).mpr ⟨dx,od⟩
  have bound := (ht.nonempty_limit_l Z oa lx dx).1.transitive _ dt
  haveₛ⟨_,_,_,_,names⟩ := first.generated_l Z hw oa lx ht hs wx lev low row lim
    (fun _ t => bound _ (rd _ t)) hp solid hx tag key gen
  haveₛ⟨W,wX,fin,sub,test⟩ := names d dx
  exact out ⟨W,wX,fin,fun _ t => rd _ (sub _ t),test⟩

end YesMetaZFC.SetTheory.InnerModel
