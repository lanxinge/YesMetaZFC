import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorBudget
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationNormalize
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism

/-! # 原关系模型中的传递成员截面与共用坐标 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实际分离一个对象的全部成员码，同时构造其诱导结构。 -/
theorem il_cut_exists_l {c N R m : M.Domain} (src : Smdl_d I c N R)
    (nonempty : ∃ x, Rd_entry_d x m R) :
    ∃ D d S, Ssub_d I c d N R D S ∧ ∀ x, M.mem x D ↔ Rd_entry_d x m R := by
  let ρ : Env M 2 := ⟨Fin.cases m (fun _ => R),fun _ => m⟩
  let φ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z φ ρ N
  have cut x : M.mem x A ↔ Rd_entry_d x m R :=
    ((sep x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 (ρ.push x) .newest (.bound 1) (.bound 2))).trans
      ⟨And.right,fun e => ⟨(src.2.2.2 x m e).1,e⟩⟩
  obtain_dep ⟨d,S,sub⟩ := smdl_substructure_l I Z src
    (fun x hx => (src.2.2.2 x m ((cut x).mp hx)).1) (nonempty.imp fun x h => (cut x).mpr h)
  exact ⟨A,d,S,sub,cut⟩

section
variable {c N R m d D S : M.Domain}
variable (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d N R D S)
local notation "L[" z "," h "]" => smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := S) (And.left (And.right (Ssub_d.target h)))
local notation "K[" z "," h "]" => smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) (And.left (And.right (Ssub_d.source h)))

/-- 小截面的包含映射只改写载体成员证书。 -/
noncomputable def il_cut_map_l (x : (L[Z,sub]).Domain) : (K[Z,sub]).Domain := ⟨x.val,sub.subset x.val x.property⟩

theorem il_cut_map_inj_l : Function.Injective (il_cut_map_l Z sub) :=
  fun _ _ eq => Subtype.ext (congrArg (fun a : (K[Z,sub]).Domain => a.val) eq)

theorem il_cut_map_mem_l (x y : (L[Z,sub]).Domain) :
    (L[Z,sub]).mem x y ↔ (K[Z,sub]).mem (il_cut_map_l Z sub x) (il_cut_map_l Z sub y) :=
  (sub.relation x.val y.val).trans ((and_iff_right x.property).trans (and_iff_right y.property))

/-- 原关系中的传递性推出实际成员满性，故所有 Δ₀ 公式可在两个原生结构间比较。 -/
theorem il_cut_map_full_l (mN : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (tr : (K[Z,sub]).TransitiveSet ⟨m,mN⟩) :
    ∀ a y, (K[Z,sub]).mem y (il_cut_map_l Z sub a) ↔ ∃ x, (L[Z,sub]).mem x a ∧ il_cut_map_l Z sub x = y := by
  intro a y
  refine ⟨fun hy => ?_,fun ⟨x,xa,eq⟩ => eq ▸ (il_cut_map_mem_l Z sub x a).mp xa⟩
  have yd := (cut y.val).mpr (tr (il_cut_map_l Z sub a) ((cut a.val).mp a.property) y hy)
  let x : (L[Z,sub]).Domain := ⟨y.val,yd⟩
  have e : il_cut_map_l Z sub x = y := Subtype.ext rfl
  exact ⟨x,(il_cut_map_mem_l Z sub x a).mpr (e.symm ▸ hy),e⟩

end

/-- 同一 κ 的全部真实坐标由成员截面的恒等图给出。 -/
theorem il_domain_coordinates_l {c N R κ : M.Domain} (src : Smdl_d I c N R) :
    ∃ E t, (∀ x, M.mem x E ↔ Rd_entry_d x κ R) ∧ Fn0_d E N t ∧
      ∀ x y, Rd_entry_d x y t ↔ M.mem x E ∧ x = y := by
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => R),fun _ => κ⟩
  let φ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  obtain_dep ⟨E,sep⟩ := ZF.separation_exists_d Z φ ρ N
  have cut x : M.mem x E ↔ Rd_entry_d x κ R :=
    ((sep x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 (ρ.push x) .newest (.bound 1) (.bound 2))).trans
      ⟨And.right,fun e => ⟨(src.2.2.2 x κ e).1,e⟩⟩
  let ξ : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  let ψ : BinarySchema 0 := BinarySchema.identityValue
  have read x y : ψ.denote ξ x y ↔ x = y := Formula.denote_identityValue_iff Z.1 ξ x y
  obtain_dep ⟨t,fn,trace⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ξ (source := E) (target := N)
    (fun x _ => ⟨x,(read x x).mpr rfl⟩)
    (fun x _ y z hy hz => ((read x y).mp hy).symm.trans ((read x z).mp hz))
    (fun x y hx h => ((read x y).mp h) ▸ (src.2.2.2 x κ ((cut x).mp hx)).1)
  exact ⟨E,t,cut,fn0_of_function_l (ZF.modelsKP Z) fn,fun x y => (trace x y).trans (and_congr_right fun _ => read x y)⟩

end YesMetaZFC.SetTheory.Pmax
