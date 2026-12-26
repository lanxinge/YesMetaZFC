import YesMetaZFC.SetTheory.SetConstruction
import YesMetaZFC.SetTheory.Shallow.Point

/-! # 需要在模型和原生集合之间传递的运算

每个条件都刻画一份实际的内部见证。若已有见证，使用它不要求模型满足 KP。
-/

namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

def Inter_d (Z X Y : M.Domain) : Prop :=
  ∀ x, M.mem x Z ↔ M.mem x X ∧ M.mem x Y

def Diff_d (Z X Y : M.Domain) : Prop :=
  ∀ x, M.mem x Z ↔ M.mem x X ∧ ¬ M.mem x Y

def Empty_d (X : M.Domain) : Prop := ∀ x, ¬ M.mem x X

def Nonempty_d (X : M.Domain) : Prop := ∃ x, M.mem x X

def Image_d (I : 𝒞.Interpretation M) (U F X : M.Domain) : Prop :=
  ∀ y, M.mem y U ↔ ∃ x, M.mem x X ∧ M.PairMember I x y F

def Preimage_d (I : 𝒞.Interpretation M) (U F Y : M.Domain) : Prop :=
  ∀ x, M.mem x U ↔ ∃ y, M.mem y Y ∧ M.PairMember I x y F

/-- 函数复合的图边证书与 `ZF.exists_compositionFunction` 的结论一致。 -/
def Comp_d (I : 𝒞.Interpretation M) (H G F A : M.Domain) : Prop :=
  ∀ x z, M.PairMember I x z H ↔ M.mem x A ∧ ∃ y, M.PairMember I x y F ∧ M.PairMember I y z G

def Identity_d (I : 𝒞.Interpretation M) (F A : M.Domain) : Prop :=
  ∀ x y, M.PairMember I x y F ↔ M.mem x A ∧ x = y

def Constant_d (I : 𝒞.Interpretation M) (F A c : M.Domain) : Prop :=
  ∀ x y, M.PairMember I x y F ↔ M.mem x A ∧ y = c

/-- H 由 F 的反向图边组成。 -/
def Reverse_d (I : 𝒞.Interpretation M) (H F : M.Domain) : Prop :=
  ∀ x y, M.PairMember I y x H ↔ M.PairMember I x y F

theorem range_image_l {I : 𝒞.Interpretation M} {F A B U : M.Domain}
    (f : M.IsSetFunctionFromTo I F A B) (r : M.IsRangeOf I U F) : Image_d I U F A := by
  intro y
  exact (r y).trans ⟨fun ⟨x,e⟩ => ⟨x,f.input_mem_of_pairMember e,e⟩, fun ⟨x,_,e⟩ => ⟨x,e⟩⟩

theorem self_subset_l (X : M.Domain) : M.MemberSubset X X := fun _ h => h

theorem same_set_l (X : M.Domain) : ∃ Y, Y = X := ⟨X,rfl⟩

theorem same_graph_l {I : 𝒞.Interpretation M} {F A B}
    (f : M.IsSetFunctionFromTo I F A B) : ∃ G, M.IsSetFunctionFromTo I G A B ∧ G = F := ⟨F,f,rfl⟩

end YesMetaZFC.SetTheory.Shallow
