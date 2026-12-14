import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreDiagram

/-! # 由局部坍塌得到 K 的类初等嵌入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y j T W' q V x y z : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
open FilterZF
include hw

namespace Dj_diagram_d
variable {P : M.Domain → M.Domain → M.Domain → Prop} (u : Dj_diagram_d k ω P)
include u

theoremₛ unique_l (xy : Dj_jump_d P x y) (xz : Dj_jump_d P x z) : y = z := by
  obtain_dep ⟨A, B, p, left, a⟩ := xy
  obtain_dep ⟨R, S, q, right, b⟩ := xz
  let l₀ : D.Domain := ⟨A, u.source left⟩
  let l₁ : D.Domain := ⟨R, u.source right⟩
  obtainₛ H, pair := ⟪{l₀, l₁}⟫ via l
  obtain_dep ⟨T, U, j, high, ht⟩ := u.cover H.property
  have tr := (u.localMap high).source
  have at' := tr A (tr H.val ht A ((pair l₀).mpr (.inl rfl)))
  have rt := tr R (tr H.val ht R ((pair l₁).mpr (.inr rfl)))
  exact (fn0_function_l k (u.localMap high).graph).1.2 x y z (u.agree left high at' x y a)
    (u.agree right high rt x z b)

omit hw in
theoremₛ ordinal_l (oa : M.IsOrdinal x) : Dj_ult_d P x := by
  obtain_dep ⟨s,os,next⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨X,Y,j,p,sx⟩ := u.cover (dj_core_ordinal_l Z s os)
  have m := u.localMap p
  obtain_dep ⟨t,ty,st⟩ := m.graph.2.1 s sx
  exact ⟨X,Y,j,p,m.target t ty x (m.above_l Z st os x next.predecessor_mem)⟩

omit hw in
theoremₛ endpoints_l (xy : Dj_jump_d P x y) : Dj_core_d k ω x ∧ Dj_ult_d P y := by
  obtain_dep ⟨X,Y,j,p,h⟩ := xy
  have bounds := (u.localMap p).graph.bound_l h
  exact ⟨(u.source p).transitive_l Z bounds.1,X,Y,j,p,bounds.2⟩

def model_l : Structure.{u} := rc_model_l Z (Dj_ult_d P) (fun _ => u.ordinal_l C)

local_alias "N" => u.model_l C

omit hw in
theoremₛ inner_l : Im_d (M := M) (N := N) Subtype.val := by
  refine ⟨fun _ _ h => Subtype.ext h, fun a b => ⟨fun ba => ?_, fun ⟨_, h, e⟩ => e ▸ h⟩,
    fun x ox => ⟨⟨x, u.ordinal_l C ox⟩, rfl⟩⟩
  obtain_dep ⟨X, Y, j, part, ay⟩ := a.property
  exact ⟨⟨b, X, Y, j, part, (u.localMap part).target a.val ay b ba⟩, ba, rfl⟩

/-- 类图只取局部常值箭头的并；任意有限多个图点都由同一实际箭头实现。 -/
theoremₛ cofinal_l :
    Gf_map_d (M := D) (N := N) (fun a b => Dj_jump_d P a.val b.val) := by
  constructor
  · intro a
    obtain_dep ⟨X, Y, j, part, ax⟩ := u.cover a.property
    obtain_dep ⟨y, yy, ay⟩ := (u.localMap part).graph.2.1 a.val ax
    exact ⟨⟨y, X, Y, j, part, yy⟩, X, Y, j, part, ay⟩
  · intro b
    obtain_dep ⟨X, Y, j, part, by'⟩ := b.property
    obtain_dep ⟨T, U, q, high, xt⟩ := u.cover (u.source part)
    have xy := u.value part high xt
    exact ⟨⟨X, u.source part⟩, ⟨Y, T, U, q, high, ((u.localMap high).graph.bound_l xy).2⟩,
      ⟨T, U, q, high, xy⟩, by'⟩
  · intro n φ dp cp ρ σ par
    obtain_dep ⟨A, all⟩ := kp_finite_cover_l l (List.ofFn ρ.bound)
    obtain_dep ⟨X, Y, j, part, ax⟩ := u.cover A.property
    have m := u.localMap part
    have entries i : Rd_entry_d (ρ.bound i).val (σ.bound i).val j := by
      have ra := (all _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).2
      obtain_dep ⟨z, _, rz⟩ := m.graph.2.1 (ρ.bound i).val (m.source A.val ax _ ra)
      have eq := u.unique_l C hw ⟨X, Y, j, part, rz⟩ (par i)
      exact eq ▸ rz
    have left := dj_core_inner_l Z ω
    have right := u.inner_l C
    exact (delta0_image_l e left.inj left.full dp ρ).trans
      ((m.delta dp cp (image_env_l (M := D) (N := M) e ρ)
        (image_env_l (M := N) (N := M) Subtype.val σ) entries).trans (delta0_image_l Subtype.val right.inj right.full dp σ).symm)

theoremₛ zfc_l : N.Models ZFC := by
  obtainₛ o, wo := ⟪ωₛ[D]⟫ via W
  apply (u.cofinal_l C hw).models_l W wo _ (dj_core_zfc_l C hw)
  have im := u.inner_l C
  refine ⟨fun a b both => Subtype.ext (Z.1.eq_of_same_members a.val b.val fun x => ?_)⟩
  exact (im.full a x).trans ((exists_congr fun z => and_congr (both z) Iff.rfl).trans (im.full b x).symm)

end Dj_diagram_d

end YesMetaZFC.SetTheory.InnerModel
