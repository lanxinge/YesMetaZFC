import YesMetaZFC.Model.Arithmetic.Z2.Reduct
import YesMetaZFC.Model.Arithmetic.Structure
import YesMetaZFC.Model.FirstOrder.Morphism

/-! # 用指定的数集族扩张数域

成员关系直接读取谓词。数域约化与原结构之间的同构取恒等数值映射；
此处只需集排序非空，对数集族不作闭包假设。
-/
namespace YesMetaZFC.Model.Arithmetic.Z2
open Logic FirstOrder
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m

noncomputable def set_structure_l (ℳ : Structure.{0,0,0,u} σ) (C : (Arithmetic.num_l ℳ → Prop) → Prop)
    (hC : Nonempty {X // C X}) : Structure.{0,0,0,u} τ where
  Carrier | .num => Arithmetic.num_l ℳ | .set => {X // C X}
  nonempty | .num => ℳ.nonempty Logic.Arithmetic.sort_m.num | .set => hC
  funcInterp
    | .zero, .nil => Arithmetic.zero_l ℳ
    | .succ, .cons n .nil => Arithmetic.succ_l n
    | .add, .cons n (.cons m .nil) => Arithmetic.add_l n m
    | .mul, .cons n (.cons m .nil) => Arithmetic.mul_l n m
  relInterp | .mem, .cons n (.cons X .nil) => X.val n

variable (ℳ : Structure.{0,0,0,u} σ) {C : (Arithmetic.num_l ℳ → Prop) → Prop} {hC : Nonempty {X // C X}}

/-- 在另一集族中逐项重用同一有限参数，仅要求实际参数的谓词属于目标集族。 -/
noncomputable def reassign_l {D : (Arithmetic.num_l ℳ → Prop) → Prop} {hD : Nonempty {P // D P}} {Δ : SortContext τ}
    (η : Env (set_structure_l ℳ C hC) [] Δ) (ok : ∀ i : Variable Δ Logic.Arithmetic.Z2.sort_m.set, D (η.freeVal i).val) :
    Env (set_structure_l ℳ D hD) [] Δ :=
  ⟨Assignment.empty, fun {s} v => match s, v with
    | .num, v => η.freeVal v
    | .set, v => ⟨(η.freeVal v).val, ok v⟩⟩

/-- 数域固定时，集族包含给出数值恒等、集合取外延包含的结构嵌入。 -/
noncomputable def set_inclusion_l {D : (Arithmetic.num_l ℳ → Prop) → Prop} {hD : Nonempty {P // D P}}
    (inc : ∀ P, C P → D P) : Str_emb (set_structure_l ℳ C hC) (set_structure_l ℳ D hD) where
  map | .num, n => n | .set, X => ⟨X.val, inc _ X.property⟩
  map_injective
    | .num => fun _ _ h => h
    | .set => fun _ _ h => Subtype.ext (congrArg (fun X : {P // D P} => X.val) h)
  relation_iff | .mem, .cons _ (.cons _ .nil) => Iff.rfl
  function_eq
    | .zero, .nil | .succ, .cons _ .nil
    | .add, .cons _ (.cons _ .nil) | .mul, .cons _ (.cons _ .nil) => rfl

noncomputable def set_reduct_iso_l : Str_iso ℳ (reduct_m (set_structure_l ℳ C hC)) where
  map | .num => id
  inverse | .num => id
  map_injective | .num => fun _ _ h => h
  left_inv | .num, _ => rfl
  right_inv | .num, _ => rfl
  relation_iff r := nomatch r
  function_eq
    | .zero, .nil | .succ, .cons _ .nil
    | .add, .cons _ (.cons _ .nil) | .mul, .cons _ (.cons _ .nil) => rfl

theoremₛ set_image_true_m (φ : Sentence σ) :
    (Logic.Arithmetic.PA.Translation.formula_m φ).TrueIn (set_structure_l ℳ C hC) ↔ φ.TrueIn ℳ := by
  apply (sentence_sat_m φ).trans
  let e := set_reduct_iso_l ℳ (C := C) (hC := hC)
  simpa only [Formula.TrueIn, Env.map_empty] using
    (e.toStr_emb.formula_iff e.surjective φ Env.empty).symm

end YesMetaZFC.Model.Arithmetic.Z2
