import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDefinability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 将带标号的顶行接到真实序列

H 在旧载体 X 内用 0 标记旧序列，用 1 标记顶行记录。
接行后顶行记录以 X 的序数高度为第一坐标，这个高度不在 X 内。
在首轮名字表里同时取得 X 和 H，再依次加入高度、记录对和实际新谓词。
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

variable {δ : M.Domain}

set_predicate Ra_append_at_d / ra_append_at_m (X H δ p) in M using (Extensional M) :=
  ⟪(p ∈ X ∧ ∃ t ∈ H, ra_tag_sat_l[0] (X,t,p)) ∨
    ∃ x ∈ X, kpair0_sat_l(p,δ,x) ∧ ∃ t ∈ H, ra_tag_sat_l[1] (X,t,x)⟫

set_predicate Ra_append_d / ra_append_m (X H δ P) in M using (Extensional M) :=
  ⟪∀ p, p ∈ P ↔ Ra_append_at_d(X,H,δ,p)⟫

private theoremₛ ra_append_at_delta_l {n} (X H δ p : Term n) : (ra_append_at_m X H δ p).IsDelta0 :=
  .disj (.conj (.mem ..) (.existsMem _ (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..)))))
    (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
      (.conj (num0_delta_l ..) (kpair0_delta_l ..))))))

include Z in
theoremₛ ra_append_exists_l (X H δ : M.Domain) : ∃ P, Ra_append_d X H δ P := by
  letₛ P := ⟪p ∈ (X ∪ (({δ} as D) × X as B) as E) | Ra_append_at_d(X,H,δ,p)⟫ using I with read
  refine ⟨P,fun p => (read p).trans ⟨And.right,fun h => ⟨(hE p).mpr ?_,h⟩⟩⟩
  rcases h with ⟨px,_⟩ | ⟨x,xx,pair,_⟩
  · exact .inl px
  · exact .inr ((hB p).mpr ⟨δ,(hD δ).mpr rfl,x,xx,pair⟩)

variable {𝒞 : OrderedPairConvention} {J : 𝒞.Interpretation M} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (ht : Ra_height_d δ X)
    (hs : Spred_d J c X H R) (step : Ra_append_d X H δ P)
include Z hw oa lx ht hs step

theoremₛ Ra_append_d.chart_l (space : M.IsFunctionSpace J E ω X) :
    ∃ B, Ra_chart_d J ω X R E B ∧ M.mem X B ∧ M.mem P B := by
  have fam := ra_chart_family_l Z hw oa lx hs space
  obtain_dep ⟨B,base,xb,hb⟩ := ra_named_base_l Z hw oa lx hs space
  -- 高度是 X 中全部序数形成的截面。
  let φ : Formula 1 4 := .conj (.mem (.bound 3) (.bound 0)) (KP.ord0_m (.bound 3))
  have cp : φ.FreeClosed := by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]
  obtain_dep ⟨D,cd,bd,form⟩ := fam.form base (φ := φ) (.conj (.mem ..) (KP.ord0_delta_l ..)) cp
    (fun X _ _ t => M.mem t X ∧ M.IsOrdinal t) (fun ρ => by
      simp only [φ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,KP.ord0_sat_l k]
      rfl)
  have dd := form X X X δ xb xb xb (fun t h => base.2.1 _ ((ht t).mp h).1) (fun t _ => ht t)
  -- 闭包中的有序对先于整张序列出现。
  obtain_dep ⟨U,cu,du,add⟩ := fam.values_l k cd
  have pu : M.MemberSubset P U := by
    intro p h
    rcases (step p).mp h with ⟨px,_⟩ | ⟨x,xx,pair,_⟩
    · exact du _ (cd.2.1 p px)
    · exact add p ⟨.opair,δ,x,δ,dd,cd.2.1 x xx,dd,rd_opair_value_l Z.1 pair⟩
  let ψ : Formula 1 4 := ra_append_at_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have cq : ψ.FreeClosed := by simp -implicitDefEqProofs [ψ]
  obtain_dep ⟨W,cw,uw,pack⟩ := fam.form cu (φ := ψ) (ra_append_at_delta_l ..) cq
    Ra_append_at_d (fun ρ => ra_append_at_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3))
  have xu := du _ (bd _ xb)
  exact ⟨W,cw,uw _ xu,pack X H δ P xu (du _ (bd _ hb)) (du _ dd) pu (fun p _ => step p)⟩

/-- 接行宏后继里的每个旧域子集由原结构的内部公式定义。 -/
theoremₛ Ra_append_d.def_l (next : Ja_step_d P X Y) (wy : M.mem W Y)
    (wd : M.MemberSubset W D) (dx : M.MemberSubset D X) : Ra_def_subset_d J ω c X D W := by
  obtainₛ E,space := ⟪ω ⟶ X⟫ using J
  obtain_dep ⟨B,chart,xb,pb⟩ := step.chart_l Z hw oa lx ht hs space
  have named := chart.cover_l Z hw oa lx hs space xb pb next wy
  exact named.def_l Z hw oa lx hs space wd dx

end YesMetaZFC.SetTheory.InnerModel
