import YesMetaZFC.Model.Arithmetic.Z2.SetDomain

/-! # 外延集域的谓词表示

把集合送到其成员谓词。原集域满足外延性时这是满嵌入，且数域映射是恒等。
原像的存在只在命题中使用。
-/
namespace YesMetaZFC.Model.Arithmetic.Z2.ExtensionalDomain
open Logic FirstOrder
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable (L : Structure.{0,0,0,u} τ)

noncomputable def Family_d (P : num_l L → Prop) : Prop := ∃ X : set_l L, ∀ n, mem_l n X ↔ P n

noncomputable def predicate_l (X : set_l L) : {P // Family_d L P} := ⟨fun n => mem_l n X, X, fun _ => Iff.rfl⟩

theoremₛ inhabited_m : Nonempty {P // Family_d L P} := by
  obtain ⟨X⟩ := L.nonempty S
  exact ⟨predicate_l L X⟩

noncomputable abbrev structure_l := set_structure_l (reduct_m L) (Family_d L) (inhabited_m L)

noncomputable def embedding_l (h : Logic.Arithmetic.Z2.extensionality_m.TrueIn L) : Str_emb L (structure_l L) where
  map | .num, n => n | .set, X => predicate_l L X
  map_injective
    | .num => fun _ _ e => e
    | .set => fun X Y e => h X Y (fun n => Iff.of_eq (congrArg (fun Z : {P // Family_d L P} => Z.val n) e))
  relation_iff | .mem, .cons _ (.cons _ .nil) => Iff.rfl
  function_eq
    | .zero, .nil | .succ, .cons _ .nil | .add, .cons _ (.cons _ .nil) | .mul, .cons _ (.cons _ .nil) => rfl

theoremₛ surjective_m (h : Logic.Arithmetic.Z2.extensionality_m.TrueIn L) :
    ∀ s, Function.Surjective ((embedding_l L h).map s)
  | .num => fun n => ⟨n, rfl⟩
  | .set => fun X => by
    obtain_dep ⟨Y, e⟩ := X.property
    exact ⟨Y, Subtype.ext (funext (fun n => propext (e n)))⟩

end YesMetaZFC.Model.Arithmetic.Z2.ExtensionalDomain
