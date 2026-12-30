import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLineBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSelfReference
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterUniform

/-! # 按内部行号生成元素与程序读回
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i y a b A V n z D p u v w α m E B Q : M.Domain}
variable {s T ρ σ τ θ K l : M.Domain}

section
/-- 由内部行号确定允许使用的理论输入，不另给本级投射以外的参数。 -/
def Rp_row_gen_d (l : M.Models KP) (ω θ n ρ : M.Domain)
    (sx : Spred_d (kp_pair_l l) c X A R) (p : M.Domain) : Prop :=
  ∃ g, Ru_at_d l ω c X θ n g ∧ Rp_gen_d ω ρ sx g p

theoremₛ Rth_level_d.kind_l {l : M.Models KP} (lev : Rth_level_d l ω c X θ n D ρ) :
    ∃ g, Ru_at_d l ω c X θ n g := by
  rcases lev.unfold_l.2.2 with ⟨zero,_⟩ | ⟨m,_,E,τ,su,prev,_⟩
  · exact ⟨.one,zero⟩
  exact ⟨.step θ m E τ,rfl,su,prev⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
include Z hw ot

/-- 同一行的语言一致，后继时由上一行的唯一性确定允许的输入。 -/
theoremₛ Ru_at_d.unique_l {g kind : Ru_kind M}
    (a : Ru_at_d k ω c X θ n g) (b : Ru_at_d k ω c X θ n kind) : g = kind := by
  cases g with
  | one =>
    change Num_d 0 n at a
    cases kind with
    | one => rfl
    | step _ _ _ _ => exact (a _ b.2.1.predecessor_mem).elim
  | step _ i _ _ =>
    obtain ⟨rfl,ni,left⟩ := a
    cases kind with
    | one =>
      change Num_d 0 n at b
      exact (b _ ni.predecessor_mem).elim
    | step _ u _ _ =>
      obtain ⟨rfl,nu,right⟩ := b
      obtain rfl := ni.predecessor_eq Z.1 (hw.members_areOrdinals k _ left.unfold_l.1) nu
      obtain ⟨rfl,rfl⟩ := left.unique_l Z hw ot right
      rfl

theoremₛ Rp_row_gen_d.read_l (sx : Spred_d I c X A R) {g : Ru_kind M}
    (at' : Ru_at_d k ω c X θ n g) (gen : Rp_row_gen_d k ω θ n ρ sx p) :
    Rp_gen_d ω ρ sx g p := by
  obtain ⟨kind,tag,all⟩ := gen
  exact Ru_at_d.unique_l Z hw ot tag at' ▸ all

/-- 若任一极限界内的支持足以生成全层，则生成参数在该界处没有整表。
允许该界不同于本行投射。
逐行辨认默认值后，使用同一个自指查询。 -/
theoremₛ Rp_row_gen_d.missing_l (sx : Spred_d I c X A R)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (ht : Ra_height_d θ X) (lev : Rth_level_d k ω c X θ n D σ)
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X) (gen : Rp_row_gen_d k ω θ n ρ sx p) :
    ∀ T, ¬ Rth_at_d D ρ p T := by
  intro T hit
  obtain ⟨g,at',names⟩ := gen
  have data : g.low X ∧ Ru_row_d k ω c X θ D g := by
    cases g with
    | one => exact ⟨trivial,lev.zero_l at'⟩
    | step _ m E τ =>
      obtain ⟨rfl,su,prev⟩ := at'
      haveₛ⟨V,σ,other,up⟩ := lev.prev_l hw su
      obtain ⟨rfl,rfl⟩ := prev.unique_l Z hw ot other
      exact ⟨prev.bound_subset_l ht ot,up⟩
  exact names.missing_l Z sx tr hw cl lim low
    (ru_cell_l Z cl data.1 data.2 hit) ((lev.entry_l Z hw ot).mp hit).2.2.1
end

section
variable (l : M.Models KP) in
/-- 按行号读默认值。在零行直接用参数，后继行再配前一行的一份低输入。 -/
set_predicate Rpi_default_d / rpi_default_m (ω c X θ n p v) in M using l,l.1 :=
  ⟪(num0_sat_l[0] (n) ∧ Formula.satisfies_extensionalEq_iff_eq(v,p)) ∨
    ∃ m D σ w, KP.succ0_sat_l(n,m) ∧ Rth_level_d(ω,c,X,θ,m,D,σ) ∧
      Rg_input_d(X,D,σ,w) ∧ kpair0_sat_l(v,p,w)⟫

variable (l : M.Models KP) in
/-- 由一个实际程序连同低序数实参唯一确定对象 y。 -/
set_predicate Rpi_term_d / rpi_term_m (ω c X θ n ρ p y) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ a i s, Rp_key_d(ω,ρ,a,i,s) ∧ ∀ z ∈ X,
    ((∃ u ∈ X, Rpi_default_d(ω,c,X,θ,n,p,u) ∧ Ssk_wit_d(ω,c,X,u,a,i,s,z)) ↔ Formula.satisfies_extensionalEq_iff_eq(z,y))⟫

variable (l : M.Models KP) in
/-- 不含元语言公式量词的逐元素生成性。 -/
set_predicate Rpi_gen_d / rpi_gen_m (ω c X θ n ρ p) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ y ∈ X, Rpi_term_d(ω,c,X,θ,n,ρ,p,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
include Z hw ot

theoremₛ rpi_default_l {g : Ru_kind M} (tag : Ru_at_d k ω c X θ n g) :
    Rpi_default_d k ω c X θ n p v ↔ Rp_default_d X g p v := by
  constructor
  · rintro (⟨zero,eq⟩ | ⟨m,D,σ,w,su,prev,hit,key⟩)
    · obtain rfl := Ru_at_d.unique_l Z hw ot tag (kind := .one) zero
      exact eq
    obtain rfl := Ru_at_d.unique_l Z hw ot tag (kind := .step θ m D σ) ⟨rfl,su,prev⟩
    exact ⟨w,hit,key⟩
  cases g with
  | one => exact fun eq => .inl ⟨tag,eq⟩
  | step _ m D σ =>
    obtain ⟨rfl,su,prev⟩ := tag
    exact fun ⟨w,hit,key⟩ => .inr ⟨m,D,σ,w,su,prev,hit,key⟩
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (oa : M.IsOrdinal α)
    (lx : Ja_value_d A α X) (sx : Spred_d I c X B R) (cx : Ra_closed_d B X)
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X)
include Z hw ot oa lx sx cx lim low

/-- 编译后仍是同一个唯一值，且无需把新参数加入支持。 -/
theoremₛ rpi_term_l {g : Ru_kind M} (tag : Ru_at_d k ω c X θ n g) :
    Rpi_term_d k ω c X θ n ρ p y ↔ Rp_term_d ω ρ sx g p y := by
  constructor
  · rintro ⟨a,i,s,key,one⟩
    haveₛ⟨Q,qx,fin,qr,read⟩ := key.value_l Z hw oa lx sx cx (g := g) (p := p) (y := y) lim low
      (fun z zx => by simpa only [rpi_default_l Z hw ot tag] using one z zx)
    exact ⟨Q,qx,fin,qr,Rp_eval_d k sx,rp_eval_l Z sx (ja_value_trans_l K lx),read⟩
  intro term
  haveₛ⟨a,i,s,key,one⟩ := term.program_l Z hw sx (ja_value_trans_l K lx) lim low
  refine ⟨a,i,s,key,fun z zx => ?_⟩
  simpa only [rpi_default_l Z hw ot tag] using one z zx

/-- 一份给定参数生成全层，当且仅当它在内部程序判据下逐元素有名字。 -/
theoremₛ rpi_gen_l (lev : Rth_level_d k ω c X θ n D σ) :
    Rpi_gen_d k ω c X θ n ρ p ↔ Rp_row_gen_d k ω θ n ρ sx p := by
  constructor
  · intro all
    haveₛ⟨g,tag⟩ := lev.kind_l
    exact ⟨g,tag,fun y yx => (rpi_term_l Z hw ot oa lx sx cx lim low tag).mp (all y yx)⟩
  rintro ⟨g,tag,gen⟩ y yx
  exact (rpi_term_l Z hw ot oa lx sx cx lim low tag).mpr (gen y yx)

end YesMetaZFC.SetTheory.InnerModel
