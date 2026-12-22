import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFunctionValues
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSequences
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFactor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedNames

/-! # 共尾度非 ω 时的可数名字集

针对可数小模型的每个像点选择一份代表，只给代表函数取统一的枚举界。
把这一站的求值表沿 j 搬运后，所有原支撑都是合法的目标标签。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {B₀ G₀' P₀ S₁ T₁ S' h₀ h₁ P₁ D₂ V₁ W₁ Y₁ U₁ y₂ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

theoremₛ Eg_hull_d.coefficients_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (hull : Eg_hull_d ω X j d ζ Y) (small : M.CardinalLessOrEqual I U ω) (fn : Fn0_d U Y g) :
    ∃ E, M.MemberSubset E X ∧ M.CardinalLessOrEqual I E ω ∧
      ∀ u y, Rd_entry_d u y g → ∃ n a f, M.mem f E ∧ Eg_name_d ω X d ζ X n a f ∧ Ee_value_d j a f y := by
  obtainₛ D,add := ⟪U ∪ X⟫
  obtainₛ R,rel,read := ⟪u,f ∈ D | ∃ n a y, rd_entry0_sat_l(u,y,g) ∧ Eg_name_d(ω,X,d,ζ,X,n,a,f) ∧
    Ee_value_d(j,a,f,y)⟫ using I
  obtain_dep ⟨L,fl,pick⟩ := dc_uniformize_countable_l Z hw dc small (Y := X) (R := R) (by
    intro u hu
    obtain_dep ⟨y,yy,uy⟩ := fn.2.1 u hu
    obtain_dep ⟨n,nw,a,ha,f,fx,ff,val⟩ := (hull.read _).mp yy
    exact ⟨f,fx,(read _ _).mpr ⟨(add _).mpr (.inl hu),(add _).mpr (.inr fx),n,a,y,uy,
      ⟨nw,ha,fx,ff⟩,val⟩⟩)
  obtainₛ E,ran := ⟪ranₛ(L)⟫ via (fn0_function_l k fl)
  refine ⟨E,fun f h => ((ran f).mp h).elim fun _ e => (fl.bound_l e).2,
    ZF.range_size_l I Z (hw.isOrdinal k) small (fn0_function_l k fl) ran,fun u y uy => ?_⟩
  obtain_dep ⟨f,_,e⟩ := fl.2.1 u (fn.bound_l uy).1
  obtain_dep ⟨_,_,n,a,z,uz,name,val⟩ := (read _ _).mp (pick u f e)
  exact ⟨n,a,f,(ran _).mpr ⟨u,e⟩,name,(fn0_function_l k fn).1.2 _ _ _ uz uy ▸ val⟩

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include hw ld lb lv ht db num cut
variable (map : Ra_delta_map_d k X Y j) (dz : Rd_entry_d d ζ j) (ty : M.TransitiveSet Y)
    (hull : Eg_hull_d ω X j d ζ Y)
include map dz ty hull

theoremₛ Eg_hull_d.bounded_names_l (dc : Dc_d I ω) (cf : ¬ M.IsCofinality I ω b)
    (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p)
    (small : M.CardinalLessOrEqual I U ω) (fg : Fn0_d U Y g) :
    M.mem ω V ∧ ∃ D f D' f', M.mem D V ∧ M.mem f X ∧ Fn0_d D X f ∧
      Rd_entry_d D D' j ∧ Rd_entry_d f f' j ∧
      ∀ u y, Rd_entry_d u y g → ∃ a, Rd_entry_d a y f' := by
  have agree := cut.agree_l Z hw lb lv ht db num
  have dx := agree.sub _ agree.index
  have src := ja_generated_source_l Z hw cut.ordinal cut.level dx
  have wv : M.mem ω V := by
    rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) ld.1 with rfl | wd | dw
    · exact agree.index
    · exact ja_value_trans_l K lv _ agree.index _ wd
    · exact (KP.mem_irrefl_d k d (hw.subset_limitOrdinal k ld d dw)).elim
  obtain_dep ⟨E,ex,size,rows⟩ := hull.coefficients_l Z hw dc small fg
  obtain_dep ⟨h,hx,fh,enum⟩ := gen.countable_bound_l Z hw ld lb lv ht db num cut rv cf ex size
  obtain_dep ⟨S,sv,space⟩ := ja_fseq_space_l Z hw lb lv wv agree.index
  obtain_dep ⟨D,dv,prod⟩ := ja_prod_l k (ja_value_closed_l K lb.1 lv).1 agree.index sv
  obtain_dep ⟨T,f,tx,fx,fn,values⟩ := ja_values_l Z cut.ordinal cut.level dx (agree.sub _ sv)
    hx fh (agree.sub _ dv) prod
  obtain_dep ⟨D',_,dd⟩ := map.inject.1.2.2 D (agree.sub _ dv)
  obtain_dep ⟨S',_,ss⟩ := map.inject.1.2.2 S (agree.sub _ sv)
  obtain_dep ⟨T',_,tt⟩ := map.inject.1.2.2 T tx
  obtain_dep ⟨h',_,hh⟩ := map.inject.1.2.2 h hx
  obtain_dep ⟨f',_,ff⟩ := map.inject.1.2.2 f fx
  have ww := map.omega_l k Z hw (agree.sub _ wv)
  have seq : Sft_fseq_d ω ζ S' := by
    transferₛ from ((sft_fseq_iff_l Z hw).mpr space) via map.delta using [ww,dz,ss,sft_fseq_delta_l]
      reading sft_fseq_sat_l
  have high : Rdg_values_d ζ S' T' h' D' f' := by
    transferₛ from values via map.delta using [dz,ss,tt,hh,dd,ff,rdg_values_delta_l] reading rdg_values_sat_l
  refine ⟨wv,D,f,D',f',dv,fx,fn,dd,ff,fun u y uy => ?_⟩
  obtain_dep ⟨n,a,v,ve,⟨nw,ha,_,vv⟩,w,vw,ay⟩ := rows _ _ uy
  obtain_dep ⟨i,iv⟩ := enum v ve
  obtain_dep ⟨i',_,ii⟩ := map.inject.1.2.2 i (src.transitive _ dx _ (fh.bound_l iv).1)
  have iw : Rd_entry_d i' w h' := by
    transferₛ from iv via map.delta using [ii,vw,hh,rd_entry0_delta_l] reading rd_entry0_sat_l
  have sa := ((sft_fseq_iff_l Z hw).mp seq a).mpr ⟨n,nw,fn0_function_l k ha.1⟩
  obtain_dep ⟨_,_,wf⟩ := (src.function_iff_l Z hw map dz ty nw vw).mp vv
  exact high.read_l k iw sa ay (fn0_function_l k wf).1

end YesMetaZFC.SetTheory.LargeCardinal
