import YesMetaZFC.SetTheory.Pmax.Closure.BoundedRepresentatives
import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalInitial
import YesMetaZFC.SetTheory.Pmax.Closure.InitialGlue

/-! # 由共尾的规范函数识别共同真实临界初段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同一并模型中用于比较的实际满射、序型及规范函数。 -/
structure Cl_canonical_cut_d (X κ θ p g : M.Domain) : Prop where
  ordinal : M.IsOrdinal θ
  ordinal_mem : M.mem θ X
  projection_mem : M.mem p X
  projection : Fn0_d κ θ p
  onto : M.IsSetSurjectiveOnto I p κ θ
  function_mem : M.mem g X
  function : Fn0_d κ κ g
  rank : Cl_canonical_d θ p g

theorem Cl_canonical_cut_d.mono_l {X Y κ θ p g : M.Domain}
    (cut : Cl_canonical_cut_d Z X κ θ p g) (sub : M.MemberSubset X Y) :
    Cl_canonical_cut_d Z Y κ θ p g :=
  ⟨cut.ordinal,sub θ cut.ordinal_mem,sub p cut.projection_mem,cut.projection,cut.onto,
    sub g cut.function_mem,cut.function,cut.rank⟩

/-- 两个给定函数在一个实际大集上严格比较。该判据不依赖商图的具体编码。 -/
noncomputable def Cl_dominates_d (U f g : M.Domain) : Prop :=
  ∃ A, M.mem A U ∧ ∀ i, M.mem i A → ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d i y g ∧ M.mem x y

/-- 共尾的规范初段给出 (3.5) 的实际传递坍塌。共尾性只需逐个支配原来的 κ 值代表。 -/
theorem cl_critical_initial_l {X κ U W : M.Domain} (cover : Cl_kp_cover_d Z X)
    (u : Sf_ultra_d X κ U) (inSource : M.MemberSubset U X) (normal : Cl_normal_d X κ U)
    (tail : ∀ n, M.mem n κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem n i)
    (ok : M.IsOrdinal κ) (kX : M.mem κ X) (ne : ∃ z, M.mem z κ)
    (each : ∀ θ, M.mem θ W → ∃ p g, Cl_canonical_cut_d Z X κ θ p g)
    (cofinal : ∀ f, M.mem f X → Fn0_d κ κ f → ∃ θ p g,
      M.mem θ W ∧ Cl_canonical_cut_d Z X κ θ p g ∧ Cl_dominates_d U f g) :
    ∃ R G c P C T h b D Θ J,
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f) ∧
      Rp_model_d I κ X U R c G P C T ∧ Rd_entry_d h b P ∧
      (∀ i y, Rd_entry_d i y h ↔ M.mem i κ ∧ y = κ) ∧
      (∀ x, M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T) ∧
      M.IsUnionOf Θ W ∧ M.IsOrdinal Θ ∧ Wc_iso_d D T Θ J := by
  obtain ⟨z,zκ⟩ := ne
  obtain_dep ⟨h,hX,hf,hc⟩ := cl_constant_cover_l Z cover kX kX
  obtain_dep ⟨R,Rm⟩ := rd_fun_exists_l K .mem X X X
  obtain_dep ⟨G,c,P,C,T,pool,model⟩ := rp_family_model_l I Z u.base hX hf R
  obtain_dep ⟨b,_,hb⟩ := model.map.projection.2.2 h ((pool h).mpr ⟨hX,hf⟩)
  let φ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  let ρ : Env M 2 := ⟨Fin.cases b (fun _ => T),fun _ => b⟩
  obtain_dep ⟨D,cut⟩ := ZF.separation_exists_d Z φ ρ C
  have below x : M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T :=
    (cut x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  have sub : M.MemberSubset κ X := by
    obtain_dep ⟨B,_,_,ss,own,tr,_,_,_⟩ := cover [κ] (by simpa using kX)
    exact fun x hx => ss x (tr κ (own κ (by simp)) x hx)
  have constantOrd i t (it : Rd_entry_d i t h) : M.IsOrdinal t := ((hc i t).mp it).2.symm ▸ ok
  have representative x (xD : M.mem x D) : ∃ f, M.mem f G ∧ Fn0_d κ κ f ∧ Rd_entry_d f x P :=
    cl_member_representative_l Z cover u.base Rm pool model kX kX zκ hc hb ((below x).mp xD).1 ((below x).mp xD).2
  have linear x (xD : M.mem x D) y (yD : M.mem y D) : x = y ∨ Rd_entry_d x y T ∨ Rd_entry_d y x T := by
    obtain_dep ⟨f,fG,ff,fx⟩ := representative x xD
    obtain_dep ⟨g,gG,gf,gy⟩ := representative y yD
    exact (cl_bounded_compare_l Z cover u Rm ok kX ((pool f).mp fG).1 ((pool g).mp gG).1 ff gf).imp
      (fun h => (rp_kernel_l I Z.1 u.base model.map fx gy).mpr h)
      (fun h => h.imp (fun h => (model.relation f g x y fx gy).mpr h) (fun h => (model.relation g f y x gy fx).mpr h))
  have segment {θ p g} (data : Cl_canonical_cut_d Z X κ θ p g) : ∃ a A F, Rd_entry_d g a P ∧
      (∀ x, M.mem x A ↔ M.mem x C ∧ Rd_entry_d x a T) ∧ Cl_initial_d A D T ∧ Wc_iso_d A T θ F := by
    have gf := data.function.mono_target_l sub
    obtain_dep ⟨a,_,ga⟩ := model.map.projection.2.2 g ((pool g).mpr ⟨data.function_mem,gf⟩)
    obtain_dep ⟨A,F,read,iso,_⟩ := cl_canonical_initial_in_l Z cover u.base u.proper inSource normal tail
      ok data.ordinal kX data.ordinal_mem data.projection_mem data.projection data.onto Rm pool model data.rank ga
    have gh : Rp_rel_d I X U R g h := by
      refine ⟨κ,u.base.top,fun i iκ => ?_⟩
      obtain_dep ⟨t,tκ,it⟩ := data.function.2.1 i iκ
      exact_pack ⟨t,sub t tκ,κ,kX,it,(hc i κ).mpr ⟨iκ,rfl⟩,(cl_mem_graph_l K Rm).mpr ⟨sub t tκ,kX,tκ⟩⟩
    refine_pack ⟨a,A,F,ga,read,⟨?_,?_⟩,iso⟩
    · intro x xA
      obtain_dep ⟨xC,xa⟩ := (read x).mp xA
      obtain_dep ⟨f,fx⟩ := (model.map.range x).mp xC
      have fg := (model.relation f g x a fx ga).mp xa
      exact (below x).mpr ⟨xC,(model.relation f h x b fx hb).mpr (cl_rp_ord_trans_l Z u.base Rm gf constantOrd fg gh)⟩
    · intro x xA y yD yx
      obtain_dep ⟨xC,xa⟩ := (read x).mp xA
      have yC := ((below y).mp yD).1
      obtain_dep ⟨f,fx⟩ := (model.map.range x).mp xC
      obtain_dep ⟨r,ry⟩ := (model.map.range y).mp yC
      have rf := (model.relation r f y x ry fx).mp yx
      have fg := (model.relation f g x a fx ga).mp xa
      have ord i t (it : Rd_entry_d i t g) := ok.mem (data.function.bound_l it).2
      have ff := model.map.functions f (model.map.projection.input_mem_of_pairMember fx)
      exact (read y).mpr ⟨yC,(model.relation r g y a ry ga).mpr (cl_rp_ord_trans_l Z u.base Rm ff ord rf fg)⟩
  obtain ⟨Θ,un⟩ := KP.exists_union K W
  have oΘ : M.IsOrdinal Θ := by
    apply KP.ordinal_of_transitive_l K
    · intro x hx y hy
      obtain_dep ⟨θ,θW,xθ⟩ := (un x).mp hx
      obtain_dep ⟨p,g,data⟩ := each θ θW
      exact (un y).mpr ⟨θ,θW,data.ordinal.transitive x xθ y hy⟩
    · intro x hx
      obtain_dep ⟨θ,θW,xθ⟩ := (un x).mp hx
      obtain_dep ⟨p,g,data⟩ := each θ θW
      exact data.ordinal.mem xθ
  obtain_dep ⟨J,iso,_⟩ := cl_initial_union_l K (ZF.separates_l Z) (D := D) (T := T) linear (by
    intro x xD
    obtain_dep ⟨f,fG,ff,fx⟩ := representative x xD
    obtain_dep ⟨θ,p,g,θW,data,dom⟩ := cofinal f ((pool f).mp fG).1 ff
    obtain_dep ⟨a,A,F,ga,read,initial,iso⟩ := segment data
    obtain_dep ⟨B,bU,d⟩ := dom
    have lt : Rp_rel_d I X U R f g := by
      refine ⟨B,bU,fun i ib => ?_⟩
      obtain_dep ⟨v,w,iv,iw,vw⟩ := d i ib
      have vX := sub v (ff.bound_l iv).2
      have wX := sub w (data.function.bound_l iw).2
      exact_pack ⟨v,vX,w,wX,iv,iw,(cl_mem_graph_l K Rm).mpr ⟨vX,wX,vw⟩⟩
    exact_pack ⟨A,θ,F,(read x).mpr ⟨((below x).mp xD).1,(model.relation f g x a fx ga).mpr lt⟩,θW,initial,iso⟩)
    (fun θ θW => by
      obtain_dep ⟨p,g,data⟩ := each θ θW
      obtain_dep ⟨a,A,F,_,_,initial,iso⟩ := segment data
      exact ⟨A,F,initial,iso⟩) un
  exact_pack ⟨R,G,c,P,C,T,h,b,D,Θ,J,Rm,pool,model,hb,hc,below,un,oΘ,iso⟩

end YesMetaZFC.SetTheory.Pmax
