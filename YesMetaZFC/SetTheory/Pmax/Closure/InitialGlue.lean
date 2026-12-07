import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalOrder

/-! # 共尾的实际良序初段拼成同一序数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Cl_initial_d (A D T : M.Domain) : Prop :=
  M.MemberSubset A D ∧ ∀ x, M.mem x A → ∀ y, M.mem y D → Rd_entry_d y x T → M.mem y A

/-- 用原集合相交取出一个非空初段，再把其中的极小元读为整个给定子集的极小元。 -/
theorem cl_initial_wf_l (K : M.Models KP) {D T : M.Domain}
    (cover : ∀ x, M.mem x D → ∃ A, M.mem x A ∧ Cl_initial_d A D T ∧ Wf_rel_d A T) : Wf_rel_d D T := by
  rintro U sub ⟨x,xU⟩
  obtain_dep ⟨A,xA,initial,wf⟩ := cover x (sub x xU)
  obtain ⟨B,cap⟩ := KP.intersection_exists_d K U A
  obtain_dep ⟨y,yB,min⟩ := wf B (fun z zB => ((cap z).mp zB).2) ⟨x,(cap x).mpr ⟨xU,xA⟩⟩
  obtain ⟨yU,yA⟩ := (cap y).mp yB
  exact ⟨y,yU,fun z zU zy => min z ((cap z).mpr ⟨zU,initial.2 y yA z (sub z zU) zy⟩) zy⟩

/-- 给定实际共尾初段及其序型集合，整个关系坍塌到这些序型的并。
    每个小塌缩都由较大塌缩的实际图限制得到。 -/
theorem cl_initial_union_l (K : M.Models KP) (sep : Sep_schema_d M) {D T W Θ : M.Domain}
    (linear : ∀ x, M.mem x D → ∀ y, M.mem y D → x = y ∨ Rd_entry_d x y T ∨ Rd_entry_d y x T)
    (cover : ∀ x, M.mem x D → ∃ A θ F, M.mem x A ∧ M.mem θ W ∧ Cl_initial_d A D T ∧ Wc_iso_d A T θ F)
    (all : ∀ θ, M.mem θ W → ∃ A F, Cl_initial_d A D T ∧ Wc_iso_d A T θ F)
    (un : M.IsUnionOf Θ W) :
    ∃ J, Wc_iso_d D T Θ J ∧ ∀ A θ F, Cl_initial_d A D T → Wc_iso_d A T θ F →
      ∀ x a, Rd_entry_d x a F → Rd_entry_d x a J := by
  have wf := cl_initial_wf_l K (D := D) (T := T) fun x xD => by
    obtain_dep ⟨A,θ,F,xA,_,initial,iso⟩ := cover x xD
    exact ⟨A,xA,initial,iso.well_founded_l K⟩
  have irr x (xD : M.mem x D) (xx : Rd_entry_d x x T) : False := by
    obtain_dep ⟨A,θ,F,xA,_,_,iso⟩ := cover x xD
    obtain_dep ⟨a,aθ,xa⟩ := iso.function.2.1 x xA
    exact KP.mem_irrefl_d K a ((iso.member x xA x xA a aθ a aθ xa xa).mp xx)
  have ext : Wc_ext_d D T := by
    intro x xD y yD same
    rcases linear x xD y yD with eq | xy | yx
    · exact eq
    · exact (irr x xD ((same x xD).mpr xy)).elim
    · exact (irr y yD ((same y yD).mp yx)).elim
  obtain_dep ⟨B,J,iso⟩ := wc_iso_exists_l K sep wf ext
  have keeps {A θ F} (init : Cl_initial_d A D T) (h : Wc_iso_d A T θ F) {x a} (xa : Rd_entry_d x a F) :
      Rd_entry_d x a J := by
    have xA := (h.function.bound_l xa).1
    obtain_dep ⟨b,_,xb⟩ := iso.function.2.1 x (init.1 x xA)
    exact (cl_initial_rank_l K sep init.1 init.2 (fun _ _ _ _ => Iff.rfl) h iso xa xb).symm ▸ xb
  have eq : B = Θ := K.1.eq_of_same_members B Θ fun a => by
    constructor
    · intro aB
      obtain_dep ⟨x,xD,xa⟩ := iso.onto a aB
      obtain_dep ⟨A,θ,F,xA,θW,initial,h⟩ := cover x xD
      obtain_dep ⟨b,bθ,xb⟩ := h.function.2.1 x xA
      have e := (fn0_function_l K iso.function).1.2 x b a (keeps initial h xb) xa
      exact (un a).mpr ⟨θ,θW,e ▸ bθ⟩
    · intro aΘ
      obtain_dep ⟨θ,θW,aθ⟩ := (un a).mp aΘ
      obtain_dep ⟨A,F,initial,h⟩ := all θ θW
      obtain_dep ⟨x,_,xa⟩ := h.onto a aθ
      exact (iso.function.bound_l (keeps initial h xa)).2
  exact ⟨J,eq ▸ iso,fun _ _ _ initial h _ _ xa => keeps initial h xa⟩

end YesMetaZFC.SetTheory.Pmax
