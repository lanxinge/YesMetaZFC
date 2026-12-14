import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapower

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

namespace Dj_core_ultra_d
variable (u : Dj_core_ultra_d k ω κ V)
include u

theoremₛ unique_l (xy : Dj_jump_d k ω κ V x y) (xz : Dj_jump_d k ω κ V x z) : y = z := by
  obtain_dep ⟨A, B, p, left, a⟩ := xy
  obtain_dep ⟨R, S, q, right, b⟩ := xz
  let l₀ : D.Domain := ⟨A, left.1⟩
  let l₁ : D.Domain := ⟨R, right.1⟩
  obtainₛ H, pair := ⟪{l₀, l₁}⟫ via l
  obtain_dep ⟨T, U, j, high, _, ht⟩ := u.cover_l C hw H.property
  have tr := high.2.1
  have at' := tr A (tr H.val ht A ((pair l₀).mpr (.inl rfl)))
  have rt := tr R (tr H.val ht R ((pair l₁).mpr (.inr rfl)))
  obtain_dep ⟨_, _, _, _, _, _, map⟩ := high.2.2.elementary
  exact map.1.1.1.2 x y z ((u.extend_l C hw left high at').2 x y a) ((u.extend_l C hw right high rt).2 x z b)

def model_l : Structure.{u} := rc_model_l Z (Dj_ult_d k ω κ V) (fun _ => u.ordinal_l C hw)

local_alias "N" => u.model_l C hw

theoremₛ inner_l : Im_d (M := M) (N := N) Subtype.val := by
  refine ⟨fun _ _ h => Subtype.ext h, fun a b => ⟨fun ba => ?_, fun ⟨_, h, e⟩ => e ▸ h⟩,
    fun x ox => ⟨⟨x, u.ordinal_l C hw ox⟩, rfl⟩⟩
  obtain_dep ⟨X, Y, j, part, ay⟩ := a.property
  exact ⟨⟨b, X, Y, j, part, part.2.2.trans a.val ay b ba⟩, ba, rfl⟩

/-- 类图只取局部常值箭头的并；任意有限多个图点都由同一实际箭头实现。 -/
theoremₛ cofinal_l :
    Gf_map_d (M := D) (N := N) (fun a b => Dj_jump_d k ω κ V a.val b.val) := by
  constructor
  · intro a
    obtain_dep ⟨X, Y, j, part, _, ax⟩ := u.cover_l C hw a.property
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := part.2.2.elementary
    obtain_dep ⟨y, yy, ay⟩ := map.1.1.2.2 a.val ax
    exact ⟨⟨y, X, Y, j, part, yy⟩, X, Y, j, part, ay⟩
  · intro b
    obtain_dep ⟨X, Y, j, part, by'⟩ := b.property
    obtain_dep ⟨T, U, q, high, _, xt⟩ := u.cover_l C hw part.1
    have xy := u.value_l C hw part high xt
    obtain_dep ⟨_, _, _, _, _, _, m⟩ := high.2.2.elementary
    exact ⟨⟨X, part.1⟩, ⟨Y, T, U, q, high, m.1.1.output_mem_of_pairMember xy⟩,
      ⟨T, U, q, high, xy⟩, by'⟩
  · intro n φ dp cp ρ σ par
    obtain_dep ⟨A, all⟩ := kp_finite_cover_l l (List.ofFn ρ.bound)
    obtain_dep ⟨X, Y, j, part, _, ax⟩ := u.cover_l C hw A.property
    obtain_dep ⟨_, _, _, _, src, dst, map⟩ := part.2.2.elementary
    have entries i : Rd_entry_d (ρ.bound i).val (σ.bound i).val j := by
      have ra := (all _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).2
      obtain_dep ⟨z, _, rz⟩ := map.1.1.2.2 (ρ.bound i).val (part.2.1 A.val ax _ ra)
      have eq := u.unique_l C hw ⟨X, Y, j, part, rz⟩ (par i)
      exact eq ▸ rz
    have left := dj_core_inner_l Z ω
    have right := u.inner_l C hw
    exact (delta0_image_l e left.inj left.full dp ρ).trans
      ((smap_delta_l I Z hw part.2.1 part.2.2.trans src dst map φ cp dp (image_env_l (M := D) (N := M) e ρ)
        (image_env_l (M := N) (N := M) Subtype.val σ) entries).trans (delta0_image_l Subtype.val right.inj right.full dp σ).symm)

theoremₛ zfc_l : N.Models ZFC := by
  obtainₛ o, wo := ⟪ωₛ[D]⟫ via W
  apply (u.cofinal_l C hw).models_l W wo _ (dj_core_zfc_l C hw)
  have im := u.inner_l C hw
  refine ⟨fun a b both => Subtype.ext (Z.1.eq_of_same_members a.val b.val fun x => ?_)⟩
  exact (im.full a x).trans ((exists_congr fun z => and_congr (both z) Iff.rfl).trans (im.full b x).symm)

end Dj_core_ultra_d

end YesMetaZFC.SetTheory.InnerModel
