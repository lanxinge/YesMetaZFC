import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentContinuity
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFactor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStationaryHulls

/-! # 共尾度为 ω 时的早站回拉

给定任意可数批低参数和共同后继的可数共尾性，
在同一平稳集内取更早一站，使因子图既命中这些参数，也在共同后继处连续。
两个输入上界所导出的测试逐项相同。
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

open Ideal
structure Ew_station_d (l : M.Models KP)
    (ω μ W₀ B L U j N A σ b V d W π ζ S F P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀ : M.Domain) : Prop where
  before : M.mem i j
  member : M.mem i U
  stage : Lr_stage_d l ω μ W₀ B L i H₀ N₀ A₀ σ₀
  closed : Ra_closed_d A₀ N₀
  factor : Spred_emb_d (kp_pair_l l) ω N₀ A₀ N A τ
  critical : Wd_crit_d (kp_pair_l l) N₀ τ i j
  triangle : ∀ x y, Rd_entry_d x y τ ↔ ∃ z, Rd_entry_d x z σ₀ ∧ Rd_entry_d y z σ
  capture : ∀ x, M.mem x P → ∃ y, Rd_entry_d y x τ
  bound : Rd_entry_d b₀ b τ
  continuous : Ra_image_union_d τ b₀ b
  limit : M.IsLimitOrdinal b₀
  level : InnerModel.Ja_value_d A₀ b₀ V₀
  image : Rd_entry_d V₀ V τ
  height : Ra_height_d b₀ V₀
  below : M.mem d₀ b₀
  size : Ra_local_size_d d₀ b₀ V₀
  restriction : M.IsRestrictionOf (kp_pair_l l) g τ V₀
  map : Ra_delta_map_d l V₀ V g
  passive : Ra_fin_map_d l V₀ A₀ V A g
  index : Rd_entry_d d₀ d g
  union : Ra_image_union_d g V₀ V
  cofinal : Ra_cofinal_d V g
  low : ∀ x, M.mem x P → M.mem x V → ∃ y, M.mem y V₀ ∧ Rd_entry_d y x g
  early : M.IsRestrictionOf (kp_pair_l l) π₀ σ₀ V₀
  early_map : Ra_delta_map_d l V₀ W π₀
  early_index : Rd_entry_d d₀ ζ π₀
  compose : ∀ x y, Rd_entry_d x y π₀ ↔ ∃ t, Rd_entry_d x t g ∧ Rd_entry_d t y π
  family : Es_family_d (kp_pair_l l) π₀ d₀ ζ S F₀
  tests : ∀ n, M.mem n ω → ∀ a, Co_inj0_d n ζ a → ∀ x y, Rd_entry_d x y g →
    (Eg_hit_d F₀ a x ↔ Eg_hit_d F a y)

/-- 回拉指定的可数批 P，同时计算两张壳图导出的测度。 -/
def Ew_pull_d (l : M.Models KP) (ω μ W₀ B L U j N A σ b V d W π ζ S F P : M.Domain) : Prop :=
  ∃ i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀,
    Ew_station_d l ω μ W₀ B L U j N A σ b V d W π ζ S F P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀

variable (hw : M.IsOmega ω) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F)
include hw lb lv ht db num map dz seq fam
variable (series : M.IsSequenceOfLength I L μ) (st : Lr_stations_d k ω μ W₀ B L U)
    (ju : M.mem j U) (acc : Oc_acc_d U j) (right : Lr_stage_d k ω μ W₀ B L j H N A σ)
    (cn : Ra_closed_d A N) (bn : M.mem b N) (vn : M.mem V N)
include series st ju acc right cn bn vn

theoremₛ Lr_stage_d.pullback_l (rest : M.IsRestrictionOf I π σ V) (cf : M.IsCofinality I ω b)
    (pn : M.MemberSubset P N) (size : M.CardinalLessOrEqual I P ω) :
    Ew_pull_d k ω μ W₀ B L U j N A σ b V d W π ζ S F P := by
  obtain_dep ⟨i,ij,iu,early⟩ := right.low_factor_l Z hw series (st.stationary.1 _ ju) (st.atStage j ju)
    acc pn size cn bn cf lb lv vn ht db num
  obtain_dep ⟨H₀,N₀,A₀,σ₀,left,cl,_⟩ := st.realize i iu
  obtain_dep ⟨τ,b₀,V₀,d₀,g,elem,crit,law,hit,bb,sup,lim,lu,uv,height,low,sz,res,
    f,fin,dd,union,co,back⟩ := early H₀ N₀ A₀ σ₀ left cl
  have tv := ja_value_trans_l K lu
  have wu := ja_nat_subset_l Z hw lu ((height d₀).mp low).1
  obtain_dep ⟨π₀,F₀,m,move,comp,measure,test⟩ := fam.factor_l Z f map hw tv wu dd dz seq
  have old : M.IsRestrictionOf I π₀ σ₀ V₀ := by
    refine ⟨m.inject.1.1.1,fun x y => (comp x y).trans ⟨?_,?_⟩⟩
    · rintro ⟨t,xt,ty⟩
      obtain ⟨xv,xt'⟩ := (res.2 x t).mp xt
      obtain_dep ⟨z,xz,tz⟩ := (law x t).mp xt'
      exact ⟨xv,right.2.1.2.1.1.1.2 t z y tz ((rest.2 t y).mp ty).2 ▸ xz⟩
    · rintro ⟨xv,xy⟩
      obtain_dep ⟨t,tv,xt⟩ := f.inject.1.2.2 x xv
      obtain_dep ⟨z,xz,tz⟩ := (law x t).mp ((res.2 x t).mp xt).2
      exact ⟨t,xt,(rest.2 t y).mpr ⟨tv,left.2.1.2.1.1.1.2 x z y xz xy ▸ tz⟩⟩
  exact ⟨i,H₀,N₀,A₀,σ₀,τ,b₀,V₀,d₀,g,π₀,F₀,ij,iu,left,cl,elem,crit,law,hit,bb,sup,lim,lu,uv,
    height,low,sz,res,f,fin,dd,union,co,back,old,m,move,comp,measure,test⟩

end YesMetaZFC.SetTheory.LargeCardinal
