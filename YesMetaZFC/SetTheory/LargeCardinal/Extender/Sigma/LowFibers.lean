import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Values
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers

/-! # 正次数代表在低层中的逐点截取
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d f g P i x y n z H D p v B T U K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M} (src : Eu_base_d k ω c X B R d H P kind)
include Z src

/-- 正次数代表 f 在低矩形 T × D 上的成员表属于低层 H。
把各列再收成函数，得到 H 中的实际函数 i ↦ f(i) ∩ T。 -/
theoremₛ Eu_base_d.low_fibers_l (dh : M.mem D H) (th : M.mem T H) (fp : M.mem f P)
    (ff : Fn0_d D X f) :
    ∃ g, M.mem g H ∧ Fn0_d D H g ∧ ∀ i x y, Rd_entry_d i x f → Rd_entry_d i y g →
      ∀ z, M.mem z y ↔ M.mem z T ∧ M.mem z x := by
  haveₛ⟨_,_,_,lim,lh,_,_,_,cut⟩ := src.levels
  have sub := ja_value_mono_l K cut.above lh cut.level
  have tr := ja_value_trans_l K cut.level
  have rules := src.ready.rules_l Z src.omega cut.ordinal cut.level src.model src.amenable
  have entry := src.ready.entry_l Z src.omega cut.ordinal cut.level src.model src.amenable
    ((src.pool _).mp fp)
  have key : Rs_def_d src.model (n := 4)
      (fun v => KPair_d M (v 3) (v 0) (v 2) ∧ M.mem (v 0) (v 1)) :=
    rs_delta_l Z src.model tr envₛ[T] (by rowₛ [sub _ th])
      (set! (z x i p _) ⟪⌜kpair0_m⌝ₚ(p,z,i) ∧ z ∈ x⟫)
      (.conj (kpair0_delta_l ..) (.mem ..)) (by closedₛ) (fun _ =>
        (Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l Z.1 ..) (Formula.satisfies_mem_iff ..)))
  let Φ := fun p => ∃ i, M.mem i X ∧ ∃ x, M.mem x X ∧ ∃ z, M.mem z X ∧
    (KPair_d M p z i ∧ M.mem z x) ∧ Rd_entry_d i x f
  have rel := rules.rename entry (fun i => ([2,1] : List (Fin 4)).get i)
  have test : Ru_def_d src.model kind (n := 1) (fun v => Φ (v 0)) :=
    rules.ex (rules.ex (rules.ex (rules.conj (src.first_l Z key) rel)))
  haveₛ⟨C,ch,prod⟩ := ja_prod_l k (ja_value_closed_l K lim.1 lh).1 th dh
  haveₛ⟨U,uh,read⟩ := src.cut_l Z ch (Ψ := Φ) test
  haveₛ⟨g,gh,fg,row⟩ := ja_fiber_graph_l Z lim.1 lh dh uh
  refine ⟨g,gh,fg,fun i x y ix iy z => (((row _ _).mp iy).2 z).trans ?_⟩
  constructor
  · rintro ⟨p,pair,pu⟩
    haveₛ⟨pc,_,_,v,_,_,_,⟨tag,zv⟩,iv⟩ := (read _).mp pu
    haveₛ⟨_,zt,_,_,mark⟩ := (prod _).mp pc
    obtain ⟨rfl,rfl⟩ := I.injective pair mark
    obtain ⟨rfl,rfl⟩ := I.injective pair tag
    exact ⟨zt,(fn0_function_l k ff).1.2 _ _ _ iv ix ▸ zv⟩
  rintro ⟨zt,zx⟩
  haveₛ⟨p,tag⟩ := I.total z i
  haveₛ⟨id',xx⟩ := ff.bound_l ix
  exact ⟨p,tag,(read _).mpr ⟨(prod p).mpr ⟨z,zt,i,id',tag⟩,i,tr _ (sub _ dh) _ id',x,xx,
    z,tr _ (sub _ th) _ zt,⟨tag,zx⟩,ix⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
