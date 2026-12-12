import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation

/-! # 初等图在传递子结构上的限制

两边所取的子结构和谓词都是已被映射的集合。用整个子结构作界，
Σ₁ 的见证翻译只剩外层的有界公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theorem Spred_s0map_d.restrict_l {X A c R Y B d S j U P e G V Q h T : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (uv : Rd_entry_d U V j) (pq : Rd_entry_d P Q j)
    (su : Spred_d I e U P G) (sv : Spred_d I h V Q T)
    (tu : M.TransitiveSet U) (tv : M.TransitiveSet V) :
    ∃ g, Spred_s1map_d I e G h T g su.1 sv.1 ∧ M.IsRestrictionOf I g j U := by
  obtain_dep ⟨g, res⟩ := ZF.exists_restriction Z I j U
  have fn := res.isSetFunctionFromTo f.inject.1 (tx U (f.inject.1.input_mem_of_pairMember uv))
  have inV {x y} (xy : Rd_entry_d x y g) : M.mem y V := by
    have r := (res.2 x y).mp xy
    exact (f.mem_l k sx sy r.2 uv).mp r.1
  have fg : M.IsSetInjectionFromTo I g U V :=
    ⟨⟨fn.1, fn.2.1, fun x hx => (fn.2.2 x hx).imp fun _ q => ⟨inV q.2, q.2⟩⟩,
      fun x y z xz yz => f.inject.2 x y z ((res.2 x z).mp xz).2 ((res.2 y z).mp yz).2⟩
  refine ⟨g, ⟨fg, ?_⟩, res⟩
  intro n p cp dp ρ η par
  let r (i : Fin n) : Fin (n+2) := i.succ.succ
  let b : Term (n+2) := .bound 0
  let t : Term (n+2) := .bound 1
  obtain ⟨q, dq, cq, read⟩ := pr_trace_sigma_l I dp cp r b t rfl rfl
  let ξ : Env M (n+2) := ⟨Fin.cases U (Fin.cases P (fun i => (ρ.bound i).val)), fun _ => U⟩
  let ζ : Env M (n+2) := ⟨Fin.cases V (Fin.cases Q (fun i => (η.bound i).val)), fun _ => V⟩
  have src : Pr_trace_env_d I (hs := su) r b t ρ ξ :=
    ⟨tu, fun _ h => h, fun i => ⟨rfl, (ρ.bound i).property⟩, fun _ _ => Iff.rfl⟩
  have dst : Pr_trace_env_d I (hs := sv) r b t η ζ :=
    ⟨tv, fun _ h => h, fun i => ⟨rfl, (η.bound i).property⟩, fun _ _ => Iff.rfl⟩
  have law := f.base_l I k sx sy tx ty dq cq ξ ζ
    (Fin.cases uv (Fin.cases pq fun i => ((res.2 _ _).mp (par i)).2))
  constructor
  · intro sat
    obtain ⟨_, ok⟩ := (read k su tu ρ).2 sat
    exact (read k sv tv η).1 ζ dst (law.mp (ok ξ src fun x _ => x.property))
  · intro sat
    obtain ⟨_, ok⟩ := (read k sv tv η).2 sat
    exact (read k su tu ρ).1 ξ src (law.mpr (ok ζ dst fun x _ => x.property))

/-- 同一带谓词 Σ₁ 初等图反射初段关系，无需事先知道原像的高度。 -/
theorem Spred_s1map_d.level_iff_l {X A c R Y B d S j a b U V : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (ob : M.IsOrdinal b) (ly : Ja_value_d B b Y)
    (uv : Rd_entry_d U V j) : Ra_level_d A U ↔ Ra_level_d B V := by
  let x := (⟨U, f.inject.1.input_mem_of_pairMember uv⟩ : {x // M.mem x X})
  let y := (⟨V, f.inject.1.output_mem_of_pairMember uv⟩ : {y // M.mem y Y})
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 1 := ⟨fun _ => x, fun _ => x⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 1 := ⟨fun _ => y, fun _ => y⟩
  let p : Formula 1 1 := pr_level_m .newest
  have eq := f.source p (pr_level_closed_l .newest rfl) (.existsE (pr_level_at_sigma1_l ..)) ρ η (fun _ => uv)
  exact (pr_level_sat_l I Z sx (ja_value_trans_l K lx) (ja_value_closed_l K oa lx) ρ .newest).symm.trans
    (eq.trans (pr_level_sat_l I Z sy (ja_value_trans_l K ly) (ja_value_closed_l K ob ly) η .newest))

end YesMetaZFC.SetTheory.InnerModel
