import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionVisibility
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage

/-! # 一次反射保留任意高的分支检验界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω j f i x η N ρ θ : M.Domain}

variable (k₀ : M.Models KP) in
private set_predicate Ek_card_d / ek_card_m (θ) in M using k₀,k₀.1 :=
  ⟪KP.ord0_sat_l(θ) ∧ ∀ i ∈ θ, ∀ f, ¬ Co_inj0_d(θ,i,f)⟫

variable (k₀ : M.Models KP) in
/-- 一条闭句同时给出任意高的内部基数及每个内部基数的反例界。 -/
set_predicate Ek_bounds_d / ek_bounds_m () bound in M using k₀,k₀.1 :=
  ⟪(∀ x, KP.ord0_sat_l(x) → ∃ θ, x ∈ θ ∧ Ek_card_d(θ)) ∧
    ∀ θ, Ek_card_d(θ) → Ek_cutoff_d(θ)⟫

/-- 壳保留同一闭句的真值，不要求在取壳前知道树和高度。 -/
def Ek_hull_d (N : M.Domain) : Prop :=
  ∃ ne : Nonempty {x // M.mem x N},
    Ek_bounds_d (M := M) ↔ Ek_bounds_d (M := rt_model_l N ne)

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ ek_hull_l (hw : M.IsOmega ω) :
    ∃ φ : Lr_formula, ∀ {N j Φ}, Lr_map_d k ω N j Φ → φ ∈ Φ → Ek_hull_d N := by
  let φ : Lr_formula := ⟨0,ek_bounds_m,by closedₛ⟩
  refine ⟨φ,fun {N j Φ} map read => ⟨map.ne_l,?_⟩⟩
  let ρ : Env (rt_model_l N map.ne_l) 0 := ⟨Fin.elim0,fun _ => ⟨ω,map.omega⟩⟩
  let η : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have law := map.sat_l Z hw read ρ η (fun i => i.elim0)
  exact (ek_bounds_sat_l k η).symm.trans (law.symm.trans
    (ek_bounds_sat_l (KPi.models_iff_l.mp map.native).1 ρ))

end

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 全部基数共用同一个含 Woodin 内模型的例外。 -/
theoremₛ ek_bounds_l : Im_woodin_d Z ∨ Ek_bounds_d (M := M) := by
  by_cases inner : Im_woodin_d Z
  · exact .inl inner
  refine .inr ⟨?_,?_⟩
  · intro x ox
    haveₛ⟨θ,ct,xt⟩ := ZF.exists_cardinalAbove Z I ox
    exact ⟨θ,xt,ct.1,fun i it f inj =>
      ZF.cardinal_not_le_member_l I Z ct it ⟨f,(co_inj0_iff_l k).mp inj⟩⟩
  intro θ card
  refine (ek_cutoff_l CM ⟨card.1,?_⟩).resolve_left inner
  rintro i it ⟨_,bij⟩
  haveₛ⟨g,inv⟩ := ZF.exists_inverseBijection Z I bij
  exact card.2 _ it g ((co_inj0_iff_l k).mpr inv.1)

theoremₛ Ek_hull_d.available_l (h : Ek_hull_d N) (tr : M.TransitiveSet N)
    (ne : Nonempty {x // M.mem x N}) (l : (rt_model_l N ne).Models KP) :
    Im_woodin_d Z ∨
    (∀ x, M.mem x N → M.IsOrdinal x → ∃ θ, M.mem x θ ∧ Ra_card_d θ N) ∧
    ∀ θ, ∀ card : Ra_card_d θ N, Ek_cutoff_d (M := rt_model_l N ne) ⟨θ,card.1⟩ := by
  rcases ek_bounds_l CM with inner | all
  · exact .inl inner
  haveₛ⟨_,eq⟩ := h
  let D := rt_model_l N ne
  have read : Ek_bounds_d (M := D) := eq.mp all
  let e : D.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  have inj {a b f : D.Domain} : Co_inj0_d a b f ↔ Co_inj0_d (e a) (e b) (e f) := by
    transferₛ via e using [co_inj0_delta_l]
  refine .inr ⟨?_,?_⟩
  · intro x xn ox
    haveₛ⟨θ,xt,ot,no⟩ := read.1 ⟨x,xn⟩ ((rt_ordinal_iff_l tr ne k _).mpr ox)
    refine ⟨θ.val,xt,θ.property,(rt_ordinal_iff_l tr ne k _).mp ot,?_⟩
    rintro i it ⟨f,fn,fi⟩
    exact no ⟨i,tr _ θ.property _ it⟩ it ⟨f,fn⟩ (inj.mpr fi)
  intro θ card
  exact read.2 _ ⟨(rt_ordinal_iff_l tr ne k _).mpr card.2.1,fun i it f fi =>
    card.2.2 i.val it ⟨f.val,f.property,inj.mp fi⟩⟩
end

end YesMetaZFC.SetTheory.LargeCardinal
