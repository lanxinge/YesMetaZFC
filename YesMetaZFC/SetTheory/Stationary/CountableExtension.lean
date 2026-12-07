import YesMetaZFC.SetTheory.Stationary.CountableGeneric

/-! # 同一个 P 中的真实低塔泛型集合

SH14 泛型性作用于 O11 已构造的同一限制集合，并给出它对每个地面稠密族的实际 Gset 证书。
不将扩张中的任意新稠密集混入地面泛型性的量词范围。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

theorem fe_countable_generic_l {ω m V P R a B K η i δ W : M.Domain} {G : M.Domain → Prop}
    (hω : M.IsOmega ω) (rank : V_d 𝕀 m V) (carrier : Ft_carrier_d 𝕀 ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M P R P G) (measurable : Measurable_d 𝕀 m)
    (ga : G a) (union : M.IsUnionOf B a) (members : ∀ X, M.mem X a → Sh14_d 𝕀 ω η B X)
    (power : M.IsPowerSetOf B K) (edge : Rd_entry_d i δ η) (hδ : M.mem δ m)
    (limit : M.IsLimitOrdinal δ) (low : V_d 𝕀 δ W) (sub : M.MemberSubset W K)
    (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {A q C L U f : E.Domain} (quot : Fe_quotient_d Z₀ (G := G) e V A q C L) (iso : Wc_iso_d C L U f) :
    ∃ Q S, Ct_carrier_d 𝕀 ω W Q ∧
      (∀ p r, Entry_d M p r S ↔ M.mem p Q ∧ M.mem r Q ∧ Ft_le_d (M := M) p r) ∧
      Cond_order_d M Q S Q ∧ Generic_d M Q S Q (fun p => M.mem p Q ∧ G p) ∧
      E.mem (e Q) U ∧ ∃ H, E.mem H U ∧
        (∀ y, E.mem y H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = y) ∧
        ∀ D, Gset_d (e Q) (e S) (e Q) (e D) H := by
  obtain_dep ⟨Q,S,small,read,valid,hQU,H,hHU,trace,_,_,_⟩ :=
    fe_countable_trace_l hZFC hω rank carrier order generic measurable hE e inj full quot iso hδ limit low
  have above := ZF.v_mono_l 𝕀 Z₀ low rank (measurable.1.1.transitive δ hδ)
  have lowGeneric := sh14_restriction_generic_l hZFC hω rank carrier order generic ga union members
    power edge limit low sub above small read
  have actual y : E.mem y H ↔ ∃ p, (M.mem p Q ∧ G p) ∧ e p = y := by
    exact (trace y).trans ⟨fun ⟨p,hp,gp,eq⟩ => ⟨p,⟨hp,gp⟩,eq⟩,
      fun ⟨p,⟨hp,gp⟩,eq⟩ => ⟨p,hp,gp,eq⟩⟩
  exact_pack ⟨Q,S,small,read,valid,lowGeneric,hQU,H,hHU,trace,
    fun _ => image_gset_l Z₀ hE.1 e inj full lowGeneric actual⟩

end YesMetaZFC.SetTheory.Stationary
