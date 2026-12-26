import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ContinuousProjection
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseForcing
open scoped YesMetaZFC.Tactic.Slim

/-! # 逐坍缩点类对任意连续原像封闭 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (s : Nat → M.Domain) (onto : Function.Surjective s)
include onto

theoremₛ Tc_stage_d.preimage_l {ω δ B A X Y f}
    (base : Baire_d I ω B) (space : Fseq_space_d I ω ω A)
    (h : Tc_stage_d I ω δ Y) (cont : Cont_d I A B f)
    (read : ∀ x y, Rd_entry_d x y f → (M.mem x X ↔ M.mem y Y)) : Tc_stage_d I ω δ X := by
  obtain ⟨Γ,Q,F,T,S,trees,pos,neg,forced⟩ := h
  have hw := base.1
  obtain ⟨J,tab,eval⟩ := tj_table_l Z base space cont
  obtainₛ H, prod := ⟪ω × Q⟫ using I
  obtain ⟨K,words⟩ := ZF.fseq_space_exists_l I Z hw H
  obtain ⟨U,tu,pu⟩ := tj_tree_l Z tab trees.sequences prod words trees.pos
  obtain ⟨V,tv,pv⟩ := tj_tree_l Z tab trees.sequences prod words trees.neg
  have match₀ {R D x} (pull : Tj_tree_d ω A J Q R K D) (proj : Tp_projection_d I ω ω H K D x) :
      ∃ y, Rd_entry_d x y f ∧ Tp_projection_d I ω ω Q F R y := by
    have fx := proj.elim fun _ h => h.2.2.1
    obtain ⟨y,_,xy⟩ := cont.1.2.2 x ((base.2 x).mpr fx)
    obtain ⟨z,fz,ev,hit⟩ := (pull.projection_l Z hw tab trees.letters trees.sequences prod words
      (fn0_of_function_l (ZF.modelsKP Z) fx)).mp proj
    exact ⟨y,xy,((eval _ _ xy z fz).mp ev).symm ▸ hit⟩
  obtain ⟨P,R,dom,order,O⟩ := td_collapse_order_l CM (δ := δ) hw
  refine ⟨Q,H,K,U,V,⟨prod,words,tu,tv⟩,?_,?_,tc_force_generic_l CM s onto dom order ?_⟩
  · intro x hx
    obtain ⟨y,xy,hy⟩ := match₀ pu hx
    exact (read x y xy).mpr (pos y hy)
  · intro x hx
    obtain ⟨y,xy,hy⟩ := match₀ pv hx
    exact fun a => neg y hy ((read _ _ xy).mp a)
  intro G gen e ei ef ground
  let ZE := preserves_zf_l O Z gen
  let k := ZF.modelsKP ZE
  have wn := image_omega_kp_l e ei ef Z k hw
  have pair' := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair k) e ei ef trees.letters
  have prod' := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair k) e ei ef prod
  have seq' := image_fseq_l Z ZE e ei ef hw wn trees.sequences
  have words' := image_fseq_l Z ZE e ei ef hw wn words
  have tab' := tab.image_l Z ZE e ei ef hw wn
  have cover := forced.generic_l CM dom order O gen e ground
  intro x fx
  have fx' := fn0_of_function_l k fx
  obtain ⟨y,fy,ev⟩ := tab'.total_l ZE wn fx'
  have push {T U} (tr : Tree_d F T) (pull : Tj_tree_d ω A J Q T K U) :=
    (pull.image_l Z tab trees.sequences words tr ZE e ei ef).projection_l ZE wn tab' pair' seq' prod' words' fx'
  exact (cover y (fn0_function_l k fy)).imp (fun hit => (push trees.pos pu).mpr ⟨y,fy,ev,hit⟩)
    (fun hit => (push trees.neg pv).mpr ⟨y,fy,ev,hit⟩)

end YesMetaZFC.SetTheory.LargeCardinal
