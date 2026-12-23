import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionRegular
import YesMetaZFC.SetTheory.Card.Properties.LimitPower

/-! # 有限元反射恢复全部有界子集并给出不可达性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c S d γ f P x y a b r δ A n z t H D v B C Q : M.Domain}
variable {T U W ρ θ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tower : Ek_tower_d ω δ C)
include tower Z

/-- 在一个后继层里给 x 的成员编号。把任意外部子集编码成一项列的集合。
若编码通过检验，它就能在同时含有该层和编码的更高层里解码。 -/
theoremₛ Ek_tower_d.subsets_l (xc : M.mem x C) (sub : M.MemberSubset A x) :
    M.mem A C ∨ Ek_failure_d ω δ C := by
  have hw := tower.omega
  haveₛ⟨d,θ,H,level,xh⟩ := tower.cover _ xc
  haveₛ⟨T,_,tr,xt,f,fc,inj⟩ := (level.hereditary _).mp xh
  have idx := (co_inj0_iff_l k).mp inj
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  haveₛ⟨o,so,ow⟩ := hw.1.2 _ zw
  have dd := (tower.height _).mpr ⟨level.index.1,level.index.2.1⟩
  obtainₛ D,space := ⟪o ⟶ d⟫ using I
  obtainₛ B,read := ⟪t ∈ D | ∃ y ∈ A, ∃ a ∈ d, rd_entry0_sat_l(y,a,f) ∧ rd_entry0_sat_l(z,a,t)⟫
  have small t (tb : M.mem t B) : Eg_tuple_d ω d t :=
    ⟨o,ow,fn0_of_function_l k ((space _).mp ((read _).mp tb).1)⟩
  by_cases check : Ek_check_d ω δ C B
  case neg =>
    refine .inr ⟨B,?_,check⟩
    intro t tb
    haveₛ⟨n,nw,ft⟩ := small _ tb
    exact ⟨n,nw,ft.mono_target_l (tower.limit.1.transitive _ dd)⟩
  have bc := check.bounded_words_l Z.1 dd small
  haveₛ⟨_,_,W,mid,bw,fw⟩ := tower.pair_l k bc fc
  haveₛ⟨_,γ,U,high,hu,wu⟩ := tower.pair_l k level.mem mid.mem
  have tu := high.transitive
  have du := tu _ hu _ level.agree.index
  have zu := tu _ (tu _ du _ level.above) _ zw
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (y B d f z) ⟪∃ t ∈ B, ∃ a ∈ d,
      ⌜rd_entry0_m⌝ₚ(y,a,f) ∧ ⌜rd_entry0_m⌝ₚ(z,a,t)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))) }
  let ρ := envₛ[B,d,f,z]
  have sat y : φ.toUnarySchema.denote ρ y ↔ ∃ t, M.mem t B ∧ ∃ a, M.mem a d ∧
      Rd_entry_d y a f ∧ Rd_entry_d z a t := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨S,sc,decode⟩ := rd_separation_l k (tower.closed_l k) tower.transitive high.mem tu φ ρ
    (by rowₛ [tu _ wu _ bw,du,tu _ wu _ fw,zu]) (tu _ hu _ xh)
  suffices A = S from .inl (this.symm ▸ sc)
  apply Z.1.eq_of_same_members
  intro y
  rw [decode,sat]
  constructor
  · intro ya
    haveₛ⟨a,ad,ya'⟩ := idx.1.2.2 y (tr _ xt _ (sub _ ya))
    obtainₛ t,fn,val := ⟪o ↦ a⟫ using I via ad
    have za := (val _ _).mpr ⟨so.predecessor_mem,rfl⟩
    exact ⟨sub _ ya,t,(read _).mpr ⟨(space _).mpr fn,y,ya,a,ad,ya',za⟩,a,ad,ya',za⟩
  rintro ⟨_,t,tb,a,_,ya,za⟩
  haveₛ⟨td,v,va,b,_,vb,zb⟩ := (read _).mp tb
  obtain rfl := ((space _).mp td).1.2 _ _ _ za zb
  exact idx.2 _ _ _ vb ya ▸ va

/-- x 的全部子集先进入含 x 的同一后继层，幂集本身因而也是共同载体的元素。 -/
theoremₛ Ek_tower_d.power_l (xc : M.mem x C) (px : M.IsPowerSetOf B x) :
    M.mem B C ∨ Ek_failure_d ω δ C := by
  by_cases bad : Ek_failure_d ω δ C
  · exact .inr bad
  haveₛ⟨_,_,_,level,xh⟩ := tower.cover _ xc
  refine tower.subsets_l Z level.mem ?_
  intro y yb
  have sub := (px _).mp yb
  have yc := (tower.subsets_l Z xc sub).resolve_right bad
  exact level.agree.subset_l k level.closed (tower.closed_l k) xh yc sub

theoremₛ Ek_tower_d.small_l (xc : M.mem x C) :
    ∃ d, M.mem d δ ∧ M.CardinalLessOrEqual I x d := by
  haveₛ⟨d,_,_,level,xh⟩ := tower.cover _ xc
  haveₛ⟨T,_,tr,xt,f,_,inj⟩ := (level.hereditary _).mp xh
  obtainₛ _,num := ⟪x ↪ T⟫ using I via tr _ xt
  exact ⟨d,(tower.height _).mpr ⟨level.index.1,level.index.2.1⟩,
    ZF.exists_compositionInjection Z I num ((co_inj0_iff_l k).mp inj)⟩

/-- 同一个反射检验同时排除短共尾列和达到 δ 的低幂集。 -/
theoremₛ Ek_tower_d.inaccessible_l :
    Ek_failure_d ω δ C ∨ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧ M.IsStrongLimitCardinal I δ := by
  by_cases bad : Ek_failure_d ω δ C
  · exact .inl bad
  have wd := tower.omega_lt_l k
  refine .inr ⟨wd,(tower.regular_l Z).resolve_right bad,
    ZF.strong_limit_of_powers_l I Z tower.limit.1 ?_⟩
  intro a ad B pb
  have ac := ((tower.height _).mp ad).1
  exact tower.small_l Z ((tower.power_l Z ac pb).resolve_right bad)

end YesMetaZFC.SetTheory.LargeCardinal
