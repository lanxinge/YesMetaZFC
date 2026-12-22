import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGeneratedEnumeration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalBound
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.CountableSelection

/-! # 后继共尾度为 ω 时的可数族层内枚举

给定 d 上的递增部分枚举，每一站在 b 中的值都有严格上界。
故在 b 中共尾的可数批要求已足以选出共尾多站。
只把各站分别延拓成层内全函数，整族无需属于本层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

set_predicate Ra_complete_d / ra_complete_m (d X h f) in M :=
  ⟪Fn0_d(d,X,f) ∧ ∀ i ∈ d, ∀ x ∈ X, rd_entry0_sat_l(i,x,h) → rd_entry0_sat_l(i,x,f)⟫

theoremₛ ja_complete_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (dx : M.mem d X) (hx : M.mem h X) (part : M.IsSetFunction I h) :
    ∃ f, M.mem f X ∧ Ra_complete_d d X h f := by
  have tx := ja_value_trans_l K lx
  obtain_dep ⟨T,xt,tr,ht⟩ := ja_transitive_enclosure_l Z lx hx
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.forallMem (.bound 2) (.imp (rd_entry0_m (.bound 1) .newest (.bound 4))
      (Formula.extensionalEq .newest (.bound 2)))
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let η : Env M 2 := ⟨Fin.cases T (fun _ => h),fun _ => X⟩
  have sat x i : φ.denote η x i ↔ ∀ y, M.mem y T → Rd_entry_d i y h → y = x := by
    simp only [φ,schema_eval,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨f,fx,fn,read⟩ := ja_uniform_l Z oa lx dx xt φ η (Fin.cases xt (fun _ => hx)) (by
    intro i _
    by_cases hit : ∃ y, Rd_entry_d i y h
    · obtain_dep ⟨y,iy⟩ := hit
      exact ⟨y,(rd_entry_transitive_l tr ht iy).2,(sat y i).mpr (fun z _ iz => part.2 _ _ _ iz iy)⟩
    · exact ⟨h,ht,(sat h i).mpr (fun z _ iz => (hit ⟨z,iz⟩).elim)⟩)
  refine ⟨f,fx,fn.mono_target_l (tx _ xt),fun i id' x _ ix => ?_⟩
  obtain_dep ⟨y,_,iy⟩ := fn.2.1 i id'
  exact ((sat y i).mp (read _ _ iy) x (rd_entry_transitive_l tr ht ix).2 ix).symm ▸ iy

structure Ra_countable_cover_d (l : M.Models KP) (ω d X T : M.Domain) : Prop where
  small : M.CardinalLessOrEqual (kp_pair_l l) T ω
  row : ∀ f, M.mem f T → M.mem f X ∧ Fn0_d d X f
  cover : ∀ x, M.mem x X → ∃ f, M.mem f T ∧ ∃ i, Rd_entry_d i x f

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include hw ld lb lv ht db num cut

theoremₛ Ra_generated_d.countable_cover_l (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p)
    (dc : Dc_d I ω) (cf : M.IsCofinality I ω b) :
    ∃ T, Ra_countable_cover_d k ω d X T := by
  obtain_dep ⟨B,chain,all⟩ := gen.enumeration_l Z hw lb lv ht db num cut rv
  obtain_dep ⟨U,co,small⟩ := (ZF.cf_omega_countable_l I Z hw).mp cf
  have dx := (cut.agree_l Z hw lb lv ht db num).sub d ((ht d).mp db).1
  obtainₛ D,add := ⟪U ∪ X⟫
  obtainₛ R,rel,read := ⟪u,f ∈ D | ∃ h ∈ B, Ra_complete_d(d,X,h,f) ∧
    ∃ i ∈ d, ∃ z ∈ b, rd_entry0_sat_l(i,z,h) ∧ u ∈ z⟫ using I
  obtain_dep ⟨J,fj,pick⟩ := dc_uniformize_countable_l Z hw dc small (Y := X) (R := R) (by
    intro u hu
    obtain_dep ⟨h,hb,good⟩ := chain.cofinal u (co.2.1 u hu)
    obtain ⟨hx,part⟩ := chain.graph h hb
    obtain_dep ⟨f,fx,comp⟩ := ja_complete_l Z cut.ordinal cut.level dx hx part
    exact ⟨f,fx,(read u f).mpr ⟨(add u).mpr (.inl hu),(add f).mpr (.inr fx),h,hb,comp,good⟩⟩)
  obtainₛ T,ran := ⟪ranₛ(J)⟫ via (fn0_function_l k fj)
  have size := ZF.range_size_l I Z (hw.isOrdinal k) small (fn0_function_l k fj) ran
  refine ⟨T,size,?_,?_⟩
  · intro f ft
    obtain_dep ⟨u,uf⟩ := (ran f).mp ft
    obtain_dep ⟨_,_,_,_,comp,_⟩ := (read u f).mp (pick u f uf)
    exact ⟨(fj.bound_l uf).2,comp.1⟩
  · intro x xx
    obtain_dep ⟨h,hb,i,id',ix⟩ := all x xx
    obtain ⟨hx,part⟩ := chain.graph h hb
    obtain_dep ⟨v,vb,bd⟩ := cut.bounded_l Z hw ld lb.1 lv lb ht db num hx part
    obtain_dep ⟨u,hu,vu⟩ := (co.2.2 v).mp vb
    obtain_dep ⟨f,_,uf⟩ := fj.2.1 u hu
    obtain_dep ⟨_,_,g,gb,comp,t,td,z,zb,tz,uz⟩ := (read u f).mp (pick u f uf)
    have sub := (chain.compare h g hb gb).resolve_right (by
      intro gh
      have zv := bd t z td zb (tz.imp fun _ a => ⟨a.1,gh _ a.2⟩)
      exact KP.mem_irrefl_d k v ((lb.1.mem vb).transitive z zv v ((lb.1.mem zb).transitive u uz v vu)))
    exact ⟨f,(ran f).mpr ⟨u,uf⟩,i,comp.2 i id' x xx (ix.imp fun _ a => ⟨a.1,sub _ a.2⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
