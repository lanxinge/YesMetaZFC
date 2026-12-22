import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # 可数共尾度处的壳迹

当目标含有一条 ω 共尾图时，反射一条这样的图。只用自然数逐点固定，
即可知像域与目标序数的交共尾。任何覆盖这段迹的因子图也在相应位置连续。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ ra_unbounded_delta_l {l} (d b f : Term l) : (ra_unbounded_m d b f).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))

theoremₛ Spred_s1_emb_d.countable_trace_l (hw : M.IsOmega ω)
    (tn : M.TransitiveSet N) (tw : M.TransitiveSet W) (wn : M.mem ω N)
    (emb : Spred_s1_emb_d I N D W B σ) (ab : Rd_entry_d a b σ)
    (lines : ∀ f, Fn0_d ω b f → M.mem f W) (cf : M.IsCofinality I ω b) :
    ∀ x, M.mem x b → ∃ z y, Rd_entry_d z y σ ∧ M.mem y b ∧ M.mem x y := by
  have map := emb.bounded_l k tn tw
  have fixed := map.omega_l k Z hw wn
  obtain_dep ⟨f,cof⟩ := cf.hasCofinalSequence
  have ff := fn0_of_function_l k cof.isSetFunctionFromTo
  have up : Ra_unbounded_d ω b f := by
    obtainₛ U,ran := ⟪ranₛ(f)⟫ via cof.isSetFunctionFromTo
    intro x xb
    obtain_dep ⟨y,yu,xy⟩ := ((cof.range_isCofinalSubset Z.1 ran).2.2 x).mp xb
    obtain_dep ⟨i,iy⟩ := (ran y).mp yu
    exact ⟨i,(ff.bound_l iy).1,y,(ff.bound_l iy).2,iy,xy⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .conj (fn0_m (.bound 1) (.bound 2) .newest) (ra_unbounded_m (.bound 1) (.bound 2) .newest)
    delta0 := deltaₛ .conj (fn0_delta_l ..) (ra_unbounded_delta_l ..) }
  let η (p : M.Domain) : Env M 2 := ⟨Fin.cases ω (fun _ => p),fun _ => N⟩
  have sat p g : φ.denote (η p) g ↔ Fn0_d ω p g ∧ Ra_unbounded_d ω p g := by
    simp only [schema_read,φ,Formula.satisfies_conj_iff,fn0_sat_l Z.1,ra_unbounded_sat_l Z.1]
    rfl
  obtain_dep ⟨g,gn,hit⟩ := (emb.exists_l k tn tw φ (η a) (η b) (Fin.cases fixed (fun _ => ab))).mpr
    ⟨f,lines f ff,(sat b f).mpr ⟨ff,up⟩⟩
  obtain ⟨fg,un⟩ := (sat a g).mp hit
  obtain_dep ⟨h,_,gh⟩ := map.inject.1.2.2 g gn
  have fh : Fn0_d ω b h := by
    transferₛ from fg via map.delta using [fixed,ab,gh,fn0_delta_l] reading fn0_sat_l
  have high : Ra_unbounded_d ω b h := by
    transferₛ from un via map.delta using [fixed,ab,gh,ra_unbounded_delta_l] reading ra_unbounded_sat_l
  intro x xb
  obtain_dep ⟨i,iw,y,yb,iy,xy⟩ := high x xb
  obtain_dep ⟨z,za,iz⟩ := fg.2.1 i iw
  obtain_dep ⟨v,_,zv⟩ := map.inject.1.2.2 z (tn _ (map.inject.1.input_mem_of_pairMember ab) _ za)
  have ii := map.natural_l Z hw tn iw (tn _ wn _ iw)
  have iv : Rd_entry_d i v h := by
    transferₛ from iz via map.delta using [ii,zv,gh,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact ⟨z,y,(fn0_function_l k fh).1.2 i v y iv iy ▸ zv,yb,xy⟩

theoremₛ Ra_delta_map_d.continuous_l (map : Ra_delta_map_d k V U j) (ab : Rd_entry_d a b j)
    (ob : M.IsOrdinal b) (reach : ∀ x, M.mem x b → ∃ z y, Rd_entry_d z y j ∧ M.mem y b ∧ M.mem x y) :
    Ra_image_union_d j a b := by
  intro x
  constructor
  · intro xb
    obtain_dep ⟨z,y,zy,yb,xy⟩ := reach x xb
    refine ⟨z,?_,y,zy,xy⟩
    transferₛ from yb via map.delta using [zy,ab] reading Formula.satisfies_mem_iff
  · rintro ⟨z,za,y,zy,xy⟩
    have yb : M.mem y b := by
      transferₛ from za via map.delta using [zy,ab] reading Formula.satisfies_mem_iff
    exact ob.transitive y yb x xy

end YesMetaZFC.SetTheory.InnerModel
