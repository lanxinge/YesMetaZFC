import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportInterpretation
import YesMetaZFC.SetTheory.Collapse.RelationMap

/-! # 低层原始关系的实际良基坍塌

低层的每个成员都有一份可由 d 枚举的传递容器。故 π 的有界像
的并已经被单点支撑覆盖，低层求值图正是原始关系的坍塌图。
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

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
include hw ob lv map dz
variable (small : Ra_enumerable_d d V)
include small

theoremₛ Ra_image_union_d.denote_l (low : Ra_image_union_d π V U) (xu : M.mem x U) :
    M.MemberSubset x U ∧ ∃ p, Eg_denote_d ω V π d ζ V p x := by
  obtain_dep ⟨D,dv,E,de,xe⟩ := (low x).mp xu
  obtain_dep ⟨C,h,cv,tc,dc,hv,fn,onto⟩ := small D dv
  obtain_dep ⟨T,_,ct⟩ := map.inject.1.2.2 C cv
  have tt : M.TransitiveSet T := by
    transferₛ from tc via map.delta using [ct] reading Formula.satisfies_isTransitive_iff
  have et : M.mem E T := by
    transferₛ from dc via map.delta using [de,ct] reading Formula.satisfies_mem_iff
  have xt := tt _ et _ xe
  have src := ja_generated_source_l Z hw ob lv (map.inject.1.input_mem_of_pairMember dz)
  obtain_dep ⟨n,a,f,⟨nw,inj,fv,D₀,sp,fun'⟩,val⟩ :=
    eg_single_names_l Z hw src map dz ct hv fn onto xt
  obtain_dep ⟨p,code⟩ := pc_triple_exists_l k n a f
  exact ⟨fun y yx => (low y).mpr ⟨C,cv,T,ct,tt _ xt _ yx⟩,p,n,a,f,code,
    ⟨nw,inj,fv,D₀,sp,fun'.mono_target_l (src.transitive _ cv)⟩,val⟩

variable (base : Ew_source_d k ω d ζ V F) (trace : Eg_trace_d ω d ζ V π F)
    (raw : Ew_raw_d ω d ζ V F G R)
include base trace raw

omit small in
/-- 指定一个传递目标，逐点给出名字即可直接认出整个商。 -/
theoremₛ Ew_raw_d.present_l (tu : M.TransitiveSet U)
    (inside : ∀ p x, Eg_denote_d ω V π d ζ V p x → M.mem x U)
    (cover : ∀ x, M.mem x U → ∃ p, Eg_denote_d ω V π d ζ V p x) :
    ∃ J, Wc_map_d G R U J ∧ ∀ p x, Rd_entry_d p x J ↔ Eg_denote_d ω V π d ζ V p x := by
  have node {p x} (val : Eg_denote_d ω V π d ζ V p x) : M.mem p G := by
    obtain_dep ⟨n,a,f,pt,name,_⟩ := val
    exact (raw.node p).mpr ⟨n,a,f,pt,name⟩
  obtainₛ J,fn,read := ⟪p ∈ G ↦ x ∈ U | Eg_denote_d(ω,V,π,d,ζ,V,p,x)⟫ using I
  case total =>
    intro p pg
    obtain_dep ⟨x,px,_⟩ := ((raw.node p).mp pg).denote_l Z hw ob lv map dz
    exact ⟨x,px⟩
  case unique =>
    intro p pg x y px py
    obtain_dep ⟨_,_,uniq⟩ := ((raw.node p).mp pg).denote_l Z hw ob lv map dz
    exact (uniq x px).symm.trans (uniq y py)
  have law p x := (read p x).trans (and_iff_right_of_imp node)
  refine ⟨J,⟨tu,fn0_of_function_l k fn,?_,?_⟩,law⟩
  · intro x xu
    obtain_dep ⟨p,px⟩ := cover x xu
    exact ⟨p,node px,(law p x).mpr px⟩
  · intro p pg x _ px y yu
    have eq {q} (qy : Eg_denote_d ω V π d ζ V q y) : Ew_cmp_d false ω d ζ F q p ↔ M.mem y x :=
      qy.compare_raw_l Z hw ob lv map dz base trace ((law p x).mp px) false
    constructor
    · intro yx
      obtain_dep ⟨q,qy⟩ := cover y yu
      exact ⟨q,node qy,(raw.edge q p).mpr ⟨node qy,pg,(eq qy).mpr yx⟩,(law q y).mpr qy⟩
    · rintro ⟨q,_,qp,qy⟩
      exact (eq ((law q y).mp qy)).mp ((raw.edge q p).mp qp).2.2

theoremₛ Ew_raw_d.interpret_l :
    ∃ U J, Ra_image_union_d π V U ∧ Wc_map_d G R U J ∧
      ∀ p x, Rd_entry_d p x J ↔ Eg_denote_d ω V π d ζ V p x := by
  obtainₛ T,ran := ⟪ranₛ(π)⟫ via map.inject.1
  obtainₛ U,un := ⟪⋃T⟫
  have low : Ra_image_union_d π V U := by
    intro x
    refine (un x).trans ⟨?_,?_⟩
    · rintro ⟨E,et,xe⟩
      obtain_dep ⟨D,de⟩ := (ran E).mp et
      exact ⟨D,map.inject.1.input_mem_of_pairMember de,E,de,xe⟩
    · rintro ⟨D,_,E,de,xe⟩
      exact ⟨E,(ran E).mpr ⟨D,de⟩,xe⟩
  have cover {x} (xu : M.mem x U) := Ra_image_union_d.denote_l Z hw ob lv map dz small low xu
  have inside p x (px : Eg_denote_d ω V π d ζ V p x) : M.mem x U := by
    obtain_dep ⟨D,E,dv,de,xe⟩ := px.enclosed_l Z hw ob lv map dz
    exact (low x).mpr ⟨D,dv,E,de,xe⟩
  obtain_dep ⟨J,col,law⟩ := raw.present_l Z hw ob lv map dz base trace (fun _ h => (cover h).1)
    inside (fun _ h => (cover h).2)
  exact ⟨U,J,low,col,law⟩

end YesMetaZFC.SetTheory.LargeCardinal
