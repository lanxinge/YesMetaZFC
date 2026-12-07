import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Hull

/-! # 传递 KP 源的实际有界操作 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在传递 KP 源内分离，返回的集合按背景成员关系逐点读取。 -/
theorem il_delta_separate_l {c X R A : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) {n}
    (φ : Delta0UnarySchema n) (ρ : Env M n) (params : ∀ i, M.mem (ρ.bound i) X) (aX : M.mem A X) :
    ∃ B, M.mem B X ∧ ∀ x, M.mem x B ↔ M.mem x A ∧ φ.toUnarySchema.denote ρ x := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let a : L.Domain := ⟨A,aX⟩
  let ξ : Env L n := ⟨fun i => ⟨ρ.bound i,params i⟩,fun _ => a⟩
  obtain_dep ⟨B,sep⟩ := KP.separation_exists_d kp φ ξ a
  have mem (x y : L.Domain) := smem_member_l I src.1 src.2 x y
  have read (x : L.Domain) : φ.toUnarySchema.denote ξ x ↔ φ.toUnarySchema.denote ρ x.val := by
    rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
    exact (smem_delta_image_l I src tr φ.delta0 (ξ.push x)).trans
      (Formula.closed_env_l φ.code.erase φ.toUnarySchema.code.closed (funext (Fin.cases rfl (fun _ => rfl))))
  refine ⟨B.val,B.property,fun x => ⟨?_,?_⟩⟩
  · intro h
    let y : L.Domain := ⟨x,tr B.val B.property x h⟩
    obtain_dep ⟨u,v⟩ := (sep y).mp ((mem y B).mpr h)
    exact ⟨(mem y a).mp u,(read y).mp v⟩
  · rintro ⟨h,v⟩
    let y : L.Domain := ⟨x,tr A aX x h⟩
    exact (mem y B).mp ((sep y).mpr ⟨(mem y a).mpr h,(read y).mpr v⟩)

/-- 在传递 KP 源内对实际存在的有界见证作一次收集。 -/
theorem il_delta_collect_l {c X R A : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) {n}
    (φ : Delta0BinarySchema n) (ρ : Env M n) (params : ∀ i, M.mem (ρ.bound i) X) (aX : M.mem A X)
    (total : ∀ x, M.mem x A → ∃ y, M.mem y X ∧ φ.toBinarySchema.denote ρ x y) :
    ∃ B, M.mem B X ∧ ∀ x, M.mem x A → ∃ y, M.mem y B ∧ φ.toBinarySchema.denote ρ x y := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let a : L.Domain := ⟨A,aX⟩
  let ξ : Env L n := ⟨fun i => ⟨ρ.bound i,params i⟩,fun _ => a⟩
  have mem := smem_member_l I src.1 src.2
  have read (x y : L.Domain) : φ.toBinarySchema.denote ξ x y ↔ φ.toBinarySchema.denote ρ x.val y.val := by
    rw [BinarySchema.denote_iff, BinarySchema.denote_iff]
    exact (smem_delta_image_l I src tr φ.delta0 ((ξ.push x).push y)).trans
      (Formula.closed_env_l φ.code.erase φ.toBinarySchema.code.closed (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
  obtain ⟨B,collect⟩ := KP.collection_exists_d kp φ ξ a (fun x hx => by
    obtain_dep ⟨y,hy,h⟩ := total x.val ((mem x a).mp hx)
    exact ⟨⟨y,hy⟩,(read x ⟨y,hy⟩).mpr h⟩)
  refine ⟨B.val,B.property,fun x hx => ?_⟩
  let x₀ : L.Domain := ⟨x,tr A aX x hx⟩
  obtain_dep ⟨y,hy,h⟩ := collect x₀ ((mem x₀ a).mpr hx)
  exact ⟨y.val,(mem y B).mp hy,(read x₀ y).mp h⟩

/-- 源的任一实际 rudimentary 运算可在 KP 中先构造，再用 Δ₀ 绝对性读回。 -/
theorem il_rudimentary_of_kp_l (K : M.Models KP) {c X R : M.Domain}
    (src : Smem_d (kp_pair_l K) c X R) (tr : M.TransitiveSet X)
    (kp : (smdl_structure_l (kp_pair_l K) (R := R) src.1.2.1).Models KP) : Rd_closed_d X := by
  intro k a b c ha hb hc d hd
  let J := kp_pair_l K
  let L := smdl_structure_l J (R := R) src.1.2.1
  let a₀ : L.Domain := ⟨a,ha⟩
  let b₀ : L.Domain := ⟨b,hb⟩
  let c₀ : L.Domain := ⟨c,hc⟩
  obtain_dep ⟨p,hp⟩ := rd_fun_exists_l kp k a₀ b₀ c₀
  let ρ : Env L 4 := ⟨fun i => [a₀,b₀,c₀,p].get i,fun _ => p⟩
  let a' : Term 4 := .bound 0
  let b' : Term 4 := .bound 1
  let c' : Term 4 := .bound 2
  let p' : Term 4 := .bound 3
  have h := (rd_graph_sat_l K (image_env_l Subtype.val ρ) k a' b' c' p').mp
    ((smem_delta_image_l J src tr (rd_graph_delta_l k a' b' c' p') ρ).mp
      ((rd_graph_sat_l kp ρ k a' b' c' p').mpr hp))
  exact (K.1.eq_of_same_members p.val d (fun x => (h x).trans (hd x).symm)) ▸ p.property

theorem il_kp_rudimentary_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) : Rd_closed_d X :=
  il_rudimentary_of_kp_l (ZF.modelsKP Z) src tr kp

end YesMetaZFC.SetTheory.Pmax
