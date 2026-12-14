import YesMetaZFC.SetTheory.Stationary.FullNormal

/-! # 全平稳集的实际单点细锥

统一闭包函数在空列处返回指定点，在非空列处对前缀应用原函数。
闭点于是包含指定点，并保持原闭包要求。构造仅用 ZF，不选择运算族。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ fs_fine_l (hZF : M.Models ZF) {ω X S A x} (hω : M.IsOmega ω)
    (hA : Fs_stationary_d I ω X S A) (hx : M.mem x X) :
    ∃ T, Fs_stationary_d I ω X S T ∧ ∀ a, M.mem a T ↔ M.mem a A ∧ M.mem x a := by
  obtainₛ T, fiber := ⟪a ∈ A | x ∈ a⟫
  obtain_dep ⟨a, ha, hxa⟩ := (Fs_stationary_d.union_l I hZF hω hA x).mp hx
  refine ⟨T, ⟨hA.1, fun a ha => hA.2.1 a ((fiber a).mp ha).1,
    ⟨a, (fiber a).mpr ⟨ha, hxa⟩⟩, ?_⟩, fiber⟩
  intro F hF
  obtainₛ E, hE := ⟪S ⟶ X⟫ using I
  obtainₛ L, hL, constant := ⟪X ↦ F⟫ using I via ((hE F).mpr hF)
  obtain_dep ⟨G, hG, graph⟩ := fs_mux_exists_l I hZF hω hA.1 hE hL hx
  obtain_dep ⟨b, hb, closed⟩ := hA.2.2.2 G hG
  obtain_dep ⟨o, ho, hoω⟩ := hω.1.1
  have empty (Y : M.Domain) : M.IsSetFunctionFromTo I o o Y :=
    ⟨(Structure.IsSequenceOfLength.empty I ho).2.1,
      (Structure.IsSequenceOfLength.empty I ho).2.2, fun i hi => (ho i hi).elim⟩
  have hxb : M.mem x b := closed o o x hoω (empty b)
    ((graph o x).mpr ⟨(hA.1 o).mpr ⟨o, hoω, empty X⟩, Or.inl ⟨ho, rfl⟩⟩)
  exact ⟨b, (fiber b).mpr ⟨hb, hxb⟩,
    fs_mux_closed_l I hZF hω hA.1 graph (hA.2.1 b hb) hxb ((constant x F).mpr ⟨hx, rfl⟩) closed⟩

end YesMetaZFC.SetTheory.Stationary
