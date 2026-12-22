import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportDifference
import YesMetaZFC.SetTheory.Collapse.RelationMap

/-! # 有限支撑商的坍塌

原始关系允许同一个值有多个名字。取坍塌像中最小的错误合并点，
就能在它的成员处消去重复代表，再用差集见证排除这次合并。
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
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include raw col

/-- 同一坍塌值的任意两个代表在大集上相等。 -/
theoremₛ Ew_raw_d.kernel_l (px : Rd_entry_d p x J) (qx : Rd_entry_d q x J) :
    Ew_cmp_d true ω d ζ F p q := by
  obtainₛ B,read := ⟪x ∈ Y | ∃ p ∈ G, ∃ q ∈ G, rd_entry0_sat_l(p,x,J) ∧ rd_entry0_sat_l(q,x,J) ∧
    ¬ ew_cmp_sat_l[true] (ω,d,ζ,F,p,q)⟫
  apply Classical.byContradiction
  intro ne
  obtain ⟨pg,xy⟩ := col.function.bound_l px
  have qg := (col.function.bound_l qx).1
  obtain_dep ⟨u,ub,min⟩ := KP.mem_minimal_exists_d k ⟨x,(read x).mpr ⟨xy,p,pg,q,qg,px,qx,ne⟩⟩
  obtain_dep ⟨_,a,ag,b,bg,au,bu,bad⟩ := (read u).mp ub
  have step {a b r} (au : Rd_entry_d a u J) (bu : Rd_entry_d b u J)
      (nr : Ew_node_d ω d ζ X r) (ra : Ew_cmp_d false ω d ζ F r a) :
      Ew_cmp_d false ω d ζ F r b := by
    have rg := (raw.node r).mpr nr
    obtain_dep ⟨v,vy,rv⟩ := col.function.2.1 r rg
    have vu := ((col.graph_l.2 a u au).2.2 v).mpr
      ⟨r,rg,(raw.edge r a).mpr ⟨rg,(col.function.bound_l au).1,ra⟩,rv⟩
    obtain_dep ⟨s,sg,sb,sv⟩ := ((col.graph_l.2 b u bu).2.2 v).mp vu
    have eq : Ew_cmp_d true ω d ζ F s r := Classical.byContradiction fun miss =>
      min v ((read v).mpr ⟨vy,s,sg,r,rg,sv,rv,miss⟩) vu
    exact ((raw.node s).mp sg).left_l Z eq base hw ((raw.edge s b).mp sb).2.2
  exact bad (ew_ext_l Z hw ob lx dx base ((raw.node a).mp ag) ((raw.node b).mp bg)
    fun _ nr => ⟨step au bu nr,step bu au nr⟩)

theoremₛ Ew_raw_d.subset_l (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J) :
    M.MemberSubset x y ↔ Ew_sub_d ω d ζ F p q := by
  have pg := (col.function.bound_l px).1
  have qg := (col.function.bound_l qy).1
  rw [ew_sub_iff_l Z hw ob lx dx base ((raw.node p).mp pg) ((raw.node q).mp qg)]
  constructor
  · intro sub r nr rp
    have rg := (raw.node r).mpr nr
    obtain_dep ⟨z,_,rz⟩ := col.function.2.1 r rg
    have zx := ((col.graph_l.2 p x px).2.2 z).mpr ⟨r,rg,(raw.edge r p).mpr ⟨rg,pg,rp⟩,rz⟩
    obtain_dep ⟨s,sg,sq,sz⟩ := ((col.graph_l.2 q y qy).2.2 z).mp (sub _ zx)
    have eq := raw.kernel_l Z hw ob lx dx base col sz rz
    exact ((raw.node s).mp sg).left_l Z eq base hw ((raw.edge s q).mp sq).2.2
  · intro imp z zx
    obtain_dep ⟨r,rg,rp,rz⟩ := ((col.graph_l.2 p x px).2.2 z).mp zx
    exact ((col.graph_l.2 q y qy).2.2 z).mpr ⟨r,rg,(raw.edge r q).mpr
      ⟨rg,qg,imp r ((raw.node r).mp rg) ((raw.edge r p).mp rp).2.2⟩,rz⟩

theoremₛ Ew_raw_d.equal_l (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J) :
    x = y ↔ Ew_cmp_d true ω d ζ F p q := by
  refine ⟨fun eq => raw.kernel_l Z hw ob lx dx base col px (eq.symm ▸ qy),fun h => ?_⟩
  have fg {p q x y} (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J)
      (eq : Ew_cmp_d true ω d ζ F p q) : M.MemberSubset x y := by
    apply (raw.subset_l Z hw ob lx dx base col px qy).mpr
    exact ((ew_cmp_iff_l true).mp eq).mono_l fun _ _ same _ _ a b _ mem => same _ _ a b ▸ mem
  exact Z.1.eq_of_same_members x y fun t => ⟨fg px qy h t,fg qy px h.symm_l t⟩

theoremₛ Ew_raw_d.member_l (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J) :
    M.mem x y ↔ Ew_cmp_d false ω d ζ F p q := by
  rw [(col.graph_l.2 q y qy).2.2 x]
  have pg := (col.function.bound_l px).1
  have qg := (col.function.bound_l qy).1
  refine ⟨?_,fun h => ⟨p,pg,(raw.edge p q).mpr ⟨pg,qg,h⟩,px⟩⟩
  rintro ⟨r,rg,rq,rx⟩
  have eq := raw.kernel_l Z hw ob lx dx base col rx px
  exact ((raw.node r).mp rg).left_l Z eq base hw ((raw.edge r q).mp rq).2.2

end YesMetaZFC.SetTheory.LargeCardinal
