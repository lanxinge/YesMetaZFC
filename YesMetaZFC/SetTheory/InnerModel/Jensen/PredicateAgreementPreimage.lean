import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # 小壳中的幂集一致性与共尾低层

枚举见证的指标可以由 d 作界。把这个有界断言和幂集截断一起搬运，
不要求反坍塌将上方低层的每个元素逐个命中。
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

private set_predicate Ra_enumeration_d / ra_enumeration_m (d V) in M :=
  ⟪∀ x ∈ V, ∃ T ∈ V, ∃ f ∈ V, Formula.satisfies_isTransitive_iff(T) ∧ x ∈ T ∧
    Fn0_d(d,T,f) ∧ ∀ y ∈ T, ∃ i ∈ d, rd_entry0_sat_l(i,y,f)⟫

private theoremₛ ra_enumeration_delta_l {n} (d V : Term n) :
    (ra_enumeration_m d V).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (Formula.isTransitive_delta0 _)
    (.conj (.mem ..) (.conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))))))))

private theoremₛ ra_enumeration_iff_l : Ra_enumerable_d d V ↔ Ra_enumeration_d d V := by
  constructor
  · intro h x xv
    obtain_dep ⟨T,f,tv,tr,xt,fv,fn,onto⟩ := h x xv
    exact ⟨T,tv,f,fv,tr,xt,fn,fun y yt => (onto y yt).imp fun _ e => ⟨(fn.bound_l e).1,e⟩⟩
  · intro h x xv
    obtain_dep ⟨T,tv,f,fv,tr,xt,fn,onto⟩ := h x xv
    exact ⟨T,f,tv,tr,xt,fv,fn,fun y yt => (onto y yt).imp fun _ e => e.2⟩

theoremₛ lr_agree_l {Φ} (hw : M.IsOmega ω) (m : Lr_map_d k ω N j Φ)
    (xy : Rd_entry_d X Y j) (uv : Rd_entry_d U V j) (ad : Rd_entry_d a d j)
    (agree : Ra_agree_d d V Y) : Ra_agree_d a U X := by
  have delta {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed) := m.delta_l Z hw φ hc hd
  have sz := ra_enumeration_iff_l.mp agree.small
  have cut : Ra_subset_cut_d Y d V := agree.power
  refine ⟨(m.mem_l Z hw ad uv).mpr agree.index,?_,ra_enumeration_iff_l.mpr ?_,?_⟩
  · transferₛ from agree.sub via delta using [uv,xy] reading Formula.satisfies_subset_iff
  · transferₛ from sz via delta using [ad,uv,ra_enumeration_delta_l] reading ra_enumeration_sat_l
  · exact (show Ra_subset_cut_d X a U by
      transferₛ from cut via delta using [xy,ad,uv,ra_subset_cut_delta_l] reading ra_subset_cut_sat_l)

theoremₛ ja_countable_layers_l (hw : M.IsOmega ω) (lv : Ja_value_d A b V)
    (cf : M.IsCofinality I ω b) :
    ∃ T, M.MemberSubset T V ∧ M.CardinalLessOrEqual I T ω ∧
      ∀ x, M.mem x V → ∃ y, M.mem y T ∧ M.mem x y := by
  obtain_dep ⟨U,⟨lb,sub,co⟩,size⟩ := (ZF.cf_omega_countable_l I Z hw).mp cf
  obtainₛ (point) F,fn,pick := ⟪i ∈ U ↦ y ∈ V | Ja_value_d(A,i,y)⟫ using I
  case value =>
    intro i iu
    obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K A i
    exact ⟨Y,ja_value_mem_l K (sub i iu) ly lv,ly,fun _ h => ja_value_unique_l K ly h⟩
  obtainₛ T,ran := ⟪ranₛ(F)⟫ via fn
  refine ⟨T,fun y yt => ((ran y).mp yt).elim fun _ e => fn.output_mem_of_pairMember e,
    ZF.range_size_l I Z (hw.isOrdinal k) size fn ran,fun x xv => ?_⟩
  obtain_dep ⟨a,ab,D,ld,xd⟩ := (ja_limit_l K lb lv x).mp xv
  obtain_dep ⟨i,iu,ai⟩ := (co a).mp ab
  obtain_dep ⟨Y,_,iy⟩ := fn.2.2 i iu
  exact ⟨Y,(ran _).mpr ⟨i,iy⟩,ja_value_mono_l K ((lb.1.mem (sub i iu)).transitive _ ai) ld
    ((pick _ _).mp iy).2 x xd⟩

end YesMetaZFC.SetTheory.InnerModel
