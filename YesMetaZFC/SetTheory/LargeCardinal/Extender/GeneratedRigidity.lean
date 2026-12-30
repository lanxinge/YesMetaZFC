import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTupleAgreement

/-! # 有限支撑生成部分上两张因子图的一致性

对 y = j(f)(a)，两图在 j(f) 及 a 的各坐标上一致即可。
特别地，若有分歧，则首个分歧坐标一定是生成元。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {O K D₁' H₁ r₂ P₁ D₁ V₁ X₁ Y₁ : M.Domain}
variable {Φ : List Lr_formula}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (tu : M.TransitiveSet U)
    (map : Ra_delta_map_d k X U j) (cl : Rd_closed_d U)
    (left : Ra_delta_map_d k U Y f) (right : Ra_delta_map_d k U Y g)
    (agree : ∀ ⦃x u y⦄, Rd_entry_d x u j → Rd_entry_d u y f → Rd_entry_d u y g)
include hw tu map left right agree

include cl in
theoremₛ Eg_at_d.factor_agree_l (nw : M.mem n ω) (inj : Fn0_d n χ a)
    (val : Eg_at_d X j d n a x) (xy : Rd_entry_d x y f)
    (low : ∀ ⦃i z⦄, M.mem i χ → Rd_entry_d i z f → Rd_entry_d i z g) : Rd_entry_d x y g := by
  haveₛ⟨h,_,⟨_,_,fh⟩,v,hv,ax⟩ := val
  have vu := map.inject.1.output_mem_of_pairMember hv
  haveₛ⟨w,_,vw⟩ := left.inject.1.2.2 v vu
  have vw' := agree hv vw
  have sv := map.unival_l k hv (ra_unival_iff_l.mpr (fun {_ _ _} => (fn0_function_l k fh).1.2 _ _ _))
  have sw := ra_unival_iff_l.mp (left.unival_l k vw sv)
  haveₛ⟨b,_,af⟩ := left.inject.1.2.2 _ (rd_entry_transitive_l tu vu ax).1
  have ag := left.tuple_agree_l Z hw tu cl right nw inj af (fun {_ _ _} ix => low (inj.bound_l ix).2)
  haveₛ⟨z,_,xz⟩ := right.inject.1.2.2 _ (left.inject.1.input_mem_of_pairMember xy)
  have by' : Rd_entry_d b y w := by
    transferₛ from ax via left.delta using [af,xy,vw,rd_entry0_delta_l] reading rd_entry0_sat_l
  have bz : Rd_entry_d b z w := by
    transferₛ from ax via right.delta using [ag,xz,vw',rd_entry0_delta_l] reading rd_entry0_sat_l
  balance [sw]

theoremₛ Eg_hull_d.rigidity_l (hull : Eg_hull_d ω X j d χ U)
    (low) : f = g := by
  apply (fn0_of_function_l k left.inject.1).ext_l Z.1 (fn0_of_function_l k right.inject.1)
  intro x xu
  haveₛ⟨n,nw,a,inj,val⟩ := (hull.read x).mp xu
  haveₛ⟨y,_,xy⟩ := left.inject.1.2.2 _ xu
  exact ⟨y,xy,val.factor_agree_l Z hw tu map hull.closed left right agree nw inj.1 xy low⟩

include cl in
/-- 先在序数坐标上比较两张图。这一步只用到生成元的定义，
即使目标并非普通有限支撑的壳也成立。 -/
theoremₛ eg_coordinates_agree_l
    (oc : M.IsOrdinal χ) (sub : M.MemberSubset d X)
    (low : ∀ ⦃i z⦄, M.mem i χ → Eg_generator_d ω X j d i → Rd_entry_d i z f → Rd_entry_d i z g) :
    ∀ ⦃i z⦄, M.mem i χ → Rd_entry_d i z f → Rd_entry_d i z g := by
  obtainₛ D,cut := ⟪i ∈ χ | ∃ z ∈ Y, rd_entry0_sat_l(i,z,f) ∧ ¬ rd_entry0_sat_l(i,z,g)⟫
  intro i z ic iz
  apply Classical.byContradiction
  intro no
  haveₛ⟨u,ud,min⟩ := KP.mem_minimal_exists_d k (set := D)
    ⟨i,(cut i).mpr ⟨ic,z,left.inject.1.output_mem_of_pairMember iz,iz,no⟩⟩
  haveₛ⟨uc,v,_,uv,bad⟩ := (cut u).mp ud
  apply bad
  apply low uc _ uv
  rintro ⟨n,nw,a,inj,h,hx,⟨B,space,fn⟩,val⟩
  have eval : Eg_at_d X j d n a u := ⟨h,hx,⟨B,space,fn.mono_target_l sub⟩,val⟩
  apply bad
  apply eval.factor_agree_l Z hw tu map cl left right agree nw inj.1 uv
  intro r y ru ry
  exact Classical.byContradiction fun miss => min r ((cut r).mpr
    ⟨oc.transitive _ uc _ ru,y,left.inject.1.output_mem_of_pairMember ry,ry,miss⟩) ru

theoremₛ Eg_hull_d.generators_agree_l (hull)
    (oc : M.IsOrdinal χ) (sub : M.MemberSubset d X)
    (low : ∀ ⦃i z⦄, M.mem i χ → Eg_generator_d ω X j d i → Rd_entry_d i z f → Rd_entry_d i z g) :
    f = g := by
  exact hull.rigidity_l Z hw tu map left right agree
    (eg_coordinates_agree_l Z hw tu map hull.closed left right agree oc sub low)

end YesMetaZFC.SetTheory.LargeCardinal
