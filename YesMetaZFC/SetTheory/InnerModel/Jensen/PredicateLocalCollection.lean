import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalHereditary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallFamily
import YesMetaZFC.SetTheory.InnerModel.Separation.Binary
open scoped YesMetaZFC.Tactic.Slim

/-! # 当旧层属于前驱时的全分离和全收集

在前驱中对任意一阶公式形成真值图。在旧层这个集合上为每个输入选一个见证。
输入集在旧层中，故其大小与取值集合的大小都不超过 κ。用已证的层界降回旧层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}
variable (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ) (lim : M.IsLimitOrdinal θ) (lx : Ja_value_d A θ X)
    (ht : Ra_height_d θ X) (kt : M.mem κ θ) (small : Ra_local_size_d κ θ X)
    (s : Ra_power_cut_d A θ X κ c U)
include Z hw lk lim lx ht kt small s
variable (xu : M.mem X U) (ne : Nonempty {x // M.mem x X})
local_alias "N" => rt_model_l X ne
include xu

omit hw lk lim lx ht kt small s xu in
/-- 包含 X 的较高层能定义 X 上的真值集。若它在旧集合上不增加子集，
与任意给定定义域相交就得到 X 内的全分离。 -/
theoremₛ ja_initial_separation_l (tr : M.TransitiveSet X) (oc : M.IsOrdinal c)
    (lu : Ja_value_d A c U) (inside : M.mem X U)
    (same : ∀ a, M.mem a X → ∀ b, M.mem b U → M.MemberSubset b a → M.mem b X) :
    Sep_schema_d N := by
  intro n φ e d
  have inc := ja_value_trans_l K lu _ inside
  haveₛ⟨B,bu,truth⟩ := rt_definable_l k (ja_value_closed_l K oc lu).1 inside inc tr ne φ e
  let ψ : Delta0UnarySchema 1 := {code := closedₛ set! (x y) ⟪x ∈ y⟫,delta0 := deltaₛ .mem ..}
  let ρ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
  haveₛ⟨D,du,read⟩ := ja_separation_l Z oc lu (inc _ d.property) ψ ρ (fun _ => bu)
  have both x : M.mem x D ↔ M.mem x d.val ∧ M.mem x B := read x
  have dx := same _ d.property _ du (fun x h => ((both x).mp h).1)
  refine ⟨⟨D,dx⟩,fun x => (both x.val).trans (and_congr_right fun _ => ?_)⟩
  exact (truth x.val).trans ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩

omit lk in
theoremₛ Ra_power_cut_d.separation_l {n} (φ : UnarySchema n) (e : Env N n) (d : N.Domain) :
    ∃ b : N.Domain, ∀ x : N.Domain, N.mem x b ↔ N.mem x d ∧ φ.denote e x := by
  have agree := s.agree_l Z hw lim lx ht kt small
  exact ja_initial_separation_l Z ne (ja_value_trans_l K lx) s.ordinal s.level xu
    (fun _ ax _ bu => agree.subset_l k (ja_value_closed_l K lim.1 lx).1
      (ja_value_closed_l K s.ordinal s.level).1 ax bu) φ e d

theoremₛ Ra_power_cut_d.collection_l .. (φ : BinarySchema n) (e d)
    (total : ∀ x : N.Domain, N.mem x d → ∃ y : N.Domain, φ.denote e x y) :
    ∃ b : N.Domain, ∀ x : N.Domain, N.mem x d → ∃ y : N.Domain, N.mem y b ∧ φ.denote e x y := by
  have tr := ja_value_trans_l K lx
  have inc := ja_value_mono_l K s.above lx s.level
  have cl := (ja_value_closed_l K s.ordinal s.level).1
  have ku := inc κ ((ht κ).mp kt).1
  have du := inc _ d.property
  have pack x y (xx : M.mem x X) (yx : M.mem y X) : ∃ p, M.mem p X ∧ KPair_d M p x y := by
    haveₛ⟨p,tag⟩ := I.total x y
    exact ⟨p,(ja_value_closed_l K lim.1 lx).1 .opair x y x xx yx xx p (rd_opair_value_l Z.1 tag),tag⟩
  haveₛ⟨R,ru,truth⟩ := rt_binary_l via [k, φ, e]
  let ψ : Delta0BinarySchema 1 := {
    code := closedₛ set! (x y R) ⟪⌜rd_entry0_m⌝ₚ(x, y, R)⟫
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  have read y x : ψ.toBinarySchema.denote ρ y x ↔ Rd_entry_d x y R := readₛ rd_entry0_sat_l Z.1 ..
  haveₛ⟨g,gu,fn,choice⟩ := ja_uniform_l Z s.ordinal s.level du xu ψ ρ (fun _ => ru) (by
    intro x xd
    let a : N.Domain := ⟨x,tr d.val d.property x xd⟩
    haveₛ⟨y,yes⟩ := total a xd
    exact ⟨y.val,y.property,(read y.val x).mpr ((truth a y).mpr yes)⟩)
  haveₛ⟨T,_,tt,dt,f,fu,num⟩ := (s.hereditary_l Z hw lk lim lx ht kt small).mp d.property
  haveₛ⟨r,hu,inj⟩ := ja_restrict_injection_l Z s.ordinal s.level fu du ku num (tt _ dt)
  have sz : Ra_small_d k κ U d.val := ⟨du,r,hu,inj⟩
  haveₛ⟨B,ran,bu,h,bh,hb⟩ := sz.image_l Z s.ordinal s.level ku gu fn
  have bx := s.small_l Z hw lk lim lx ht kt small bu
    (fun y hy => ((ran y).mp hy).elim fun _ v => (fn.bound_l v).2) bh hb
  refine ⟨⟨B,bx⟩,fun x xd => ?_⟩
  haveₛ⟨y,yx,xy⟩ := fn.2.1 x.val xd
  exact ⟨⟨y,yx⟩,(ran y).mpr ⟨x.val,xy⟩,(truth x ⟨y,yx⟩).mp ((read y x.val).mp (choice _ _ xy))⟩

end YesMetaZFC.SetTheory.InnerModel
