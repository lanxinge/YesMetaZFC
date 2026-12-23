import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterDiagonal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSolidity

/-! # 由指定参数的生成性和高位见证认回标准参数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i A n z t h D q p u v w α E B Q s : M.Domain}
variable {ρ σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g : Ru_kind M}
include Z

/-- 理论条目和允许的默认值一一对应。后继行的低表见证
放在默认参数包之外，故这里不改变原有的参数坐标。 -/
theoremₛ ru_cell_l (cl : Rd_closed_d X) (low : g.low X)
    (row : Ru_row_d k ω c X θ D g) (line : Rth_at_d D ρ p Q) (z : M.Domain) :
    M.mem z Q ↔ ∃ v, M.mem v X ∧ Rp_default_d X g p v ∧ Ra_mc_row_d k ω c X ρ v z := by
  cases g with
  | one =>
    haveₛ⟨_,px,_,code⟩ := (Rth_base_d.read_l row).mp line
    refine (code z).trans ⟨fun h => ⟨p,px,rfl,h⟩,?_⟩
    rintro ⟨v,_,eq,h⟩
    change v = p at eq
    exact eq ▸ h
  | step _ _ E σ =>
    haveₛ⟨_,px,_,code⟩ := (Rth_next_d.read_l row).mp line
    change M.MemberSubset σ X at low
    refine (code z).trans ⟨?_,?_⟩
    · rintro ⟨i,is',q,qx,t,tx,line,v,key,yes⟩
      have vx := key.closed_l k cl px (low _ is') qx tx
      haveₛ⟨s,qt,w,iw,pw⟩ := key
      exact ⟨v,vx,⟨w,⟨i,is',q,qx,t,tx,line,s,qt,iw⟩,pw⟩,yes⟩
    rintro ⟨v,_,⟨w,⟨i,is',q,qx,t,tx,line,s,qt,iw⟩,pw⟩,yes⟩
    exact ⟨i,is',q,qx,t,tx,line,v,⟨s,qt,w,iw,pw⟩,yes⟩

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (low : g.low X)
    (row : Ru_row_d k ω c X θ D g) (lim : M.IsLimitOrdinal ρ)
    (key : KPair_d M p P h) (gen : Rp_gen_d ω ρ hs g p)
include hw oa lx hs low row lim key gen

theoremₛ Rp_gen_d.no_data_l (sub : M.MemberSubset ρ X) : ¬ Rp_data_d D ρ P h := by
  rintro ⟨u,Q,tag,line⟩
  obtain rfl := I.unique key tag
  have cl := (ja_value_closed_l K oa lx).1
  have missing := gen.missing_l Z hs (ja_value_trans_l K lx) hw cl lim sub (ru_cell_l Z cl low row line)
  cases g with
  | one => exact missing ((Rth_base_d.read_l row).mp line).2.2.1
  | step _ _ _ _ => exact missing ((Rth_next_d.read_l row).mp line).2.2.1

/-- 对所给常量包，生成性给出缺表，坚实性排除一切更小参数。 -/
theoremₛ Rp_gen_d.standard_l (ht : Ra_height_d θ X) (wx : M.mem ω X)
    (lev : Rth_level_d k ω c X θ n D ρ)
    (param : Rp_param_d k ω θ ρ P) (solid : Rp_solid_d D P h) :
    Rp_std_d k ω θ D ρ P h := by
  rcases lev.unfold_l.2.1.1 with eq | ⟨rt,_⟩
  · have empty : Num_d 0 P := fun i ip => KP.mem_irrefl_d k i (param.2.2 _ ip _ (eq.symm ▸ param.2.1 _ ip))
    exact eq.symm ▸ rp_full_height_l Z hw empty
  have sub := ja_value_trans_l K lx _ ((ht _).mp rt).1
  exact solid.standard_l Z hw oa lx ht hs wx lev param rt (gen.no_data_l Z hw oa lx hs low row lim key sub)

end YesMetaZFC.SetTheory.InnerModel
