import YesMetaZFC.Model.Arithmetic.RCA0.IdealModel
import YesMetaZFC.Model.Arithmetic.RCA0.ScottCoding
import YesMetaZFC.Model.Arithmetic.ACA0.OmegaTree

/-! # 图灵理想的 ω 模型与 Scott 路径条件

比较两种真实树码。由堆码转向 Scott 树时核对整段前缀，
由 Scott 树转向堆码时直接查询同一串方向位的规范码。两次转换均相对于原树可计算。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.BinaryWord
open Logic.Arithmetic.ACA0.Tree PA.Scott ACA0.Tree ScottCoding
set_option autoImplicit false
variable {S : (Nat → Bool) → Prop} (hI : Ideal_d S)
local notation "𝒩" => ideal_l hI

theorem scott_wkl_iff_m : Scott_d S ↔ Theory.Models 𝒩 Logic.Arithmetic.WKL0.theory_m := by
  constructor
  · intro hS
    apply Theory.models_insert.mpr
    refine ⟨wkl_iff_m.mpr ?_, ideal_models_m hI⟩
    intro T inf
    obtain ⟨X, hx, ex⟩ := T.property
    have htree := hI.down_m X (checked_l X) hx (checked_rec_m X)
    have levels := (omega_inf_m (C := Family_d S) (hC := hI.nonempty_m) T).mp inf
    obtain ⟨r, hr, path⟩ := hS.path_m _ htree (checked_prefix_m X) (by
      intro n
      obtain ⟨f, hf⟩ := levels n
      exact ⟨path_l f n, path_length f n, (checked_path_m X f n).mpr (fun k hk => (ex _).mp (hf k hk))⟩)
    let B : Z2.set_l 𝒩 := ⟨fun i => r i = true, r, hr, fun _ => Iff.rfl⟩
    refine ⟨B, (omega_path_m (C := Family_d S) (hC := hI.nonempty_m) T B r (fun _ => Iff.rfl)).mpr ?_⟩
    intro n
    exact (ex _).mpr ((checked_path_m X r n).mp (path n) n (Nat.le_refl _))
  · intro hW
    refine ⟨hI, ?_⟩
    intro X hx pref inf
    let Y (a : Nat) := X (packed_l a)
    have hy : S Y := hI.down_m X Y hx (query_m X packed_rec_m)
    let T : Z2.set_l 𝒩 := ⟨fun i => Y i = true, Y, hy, fun _ => Iff.rfl⟩
    have ht : Inf_d T (root_l 𝒩) := by
      apply (omega_inf_m (C := Family_d S) (hC := hI.nonempty_m) T).mpr
      intro n
      obtain ⟨l, rfl, hl⟩ := inf n
      obtain ⟨f, ef⟩ := list_path_m l
      refine ⟨f, fun k hk => ?_⟩
      change X (packed_l (word_l f k)) = true
      rw [packed_word_m, ← path_take f hk, ← ef]
      exact pref l hl k
    have hw := wkl_iff_m.mp (hW wkl_m (.inl rfl))
    obtain ⟨B, hB⟩ := hw T ht
    obtain ⟨r, hr, er⟩ := B.property
    have h := (omega_path_m (C := Family_d S) (hC := hI.nonempty_m) T B r er).mp hB
    refine ⟨r, hr, fun n => ?_⟩
    simpa only [T, Y, packed_word_m] using h n

end YesMetaZFC.Model.Arithmetic.RCA0
