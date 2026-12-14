import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.AxiomEncode
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.FiniteAxiomBasis

/-! # 公理族的依赖证书与有限基

任意参数族只要求证书可往返，不能从可编解码性推出有限生成性。
有限生成的节点同时组合这两项结构，理论并的左右次序同时决定标签和公理表次序。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
open Nonlogical.BasicSetTheory NatPacket
set_option autoImplicit false

structure Ax_code (T : SetTheory) where
  presentation : AxiomPresentation T
  decode : AxiomDecoder presentation
  codec : AxiomCodec decode

namespace Ax_code
variable {T U : SetTheory}

noncomputable def singleton (φ : SetSentence) : Ax_code (Theory.singleton φ) :=
  ⟨.singleton φ, AxiomDecoder.singleton φ, .singleton φ⟩

noncomputable def union (A : Ax_code T) (B : Ax_code U) : Ax_code (Theory.union T U) :=
  ⟨.union A.presentation B.presentation, AxiomDecoder.union A.decode B.decode, .union A.codec B.codec⟩

noncomputable def indexed {α : Type} {F : α → SetTheory}
    (d : Tree → Option α) (e : α → Tree) (h : ∀ a, d (e a) = some a) (A : ∀ a, Ax_code (F a)) :
    Ax_code (fun φ => ∃ a, F a φ) :=
  ⟨.indexed (fun a => (A a).presentation), AxiomDecoder.indexed d (fun a => (A a).decode),
    .indexed e h (fun a => (A a).codec)⟩

noncomputable def read (A : Ax_code T) (t : Tree) : Option SetSentence :=
  (A.decode t).map A.presentation.sentence

theoremₛ read_left (A : Ax_code T) (B : Ax_code U) (t : Tree) :
    (A.union B).read (.node 0 [t]) = A.read t := by
  change ((A.decode t).map Sum.inl).map (Sum.elim A.presentation.sentence B.presentation.sentence) = _
  simp only [read, Option.map_map, Function.comp_def, Sum.elim_inl]

theoremₛ read_indexed {α : Type} {F : α → SetTheory}
    (d : Tree → Option α) (e : α → Tree) (h : ∀ a, d (e a) = some a) (A : ∀ a, Ax_code (F a))
    (x t : Tree) :
    (indexed d e h A).read (.node 0 [x,t]) = (d x).bind (fun a => (A a).read t) := by
  change ((d x).bind (fun a => ((A a).decode t).bind
    (fun c => some (⟨a,c⟩ : (a : α) × (A a).presentation.Certificate)))).map
    (fun c => (A c.1).presentation.sentence c.2) = _
  cases d x with
  | none => rfl
  | some a => simp only [Option.bind_some, read]; cases (A a).decode t <;> rfl

end Ax_code

structure Ax (T : SetTheory) where
  raw : Ax_code T
  basis : FiniteAxiomBasis T

namespace Ax
variable {T U : SetTheory}

noncomputable def singleton (φ : SetSentence) : Ax (Theory.singleton φ) :=
  ⟨.singleton φ, .singleton φ⟩

noncomputable def union (A : Ax T) (B : Ax U) : Ax (Theory.union T U) :=
  ⟨A.raw.union B.raw, A.basis.union B.basis⟩

noncomputable def insert (φ : SetSentence) (A : Ax T) : Ax (Theory.insert φ T) :=
  ⟨(Ax_code.singleton φ).union A.raw, .insert φ A.basis⟩

end Ax
end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
