import YesMetaZFC.SetTheory.Ideal.WeakWellFounded
import YesMetaZFC.Model.Forcing.Ground.WeakNameImage

/-! # 同一个滤子下的弱扩张包含 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u
variable {M N : Structure.{u}}

/-- 成员满地面包含沿原名字搬运，扩张包含仍成员满，且在实际小图上逐点固定。 -/
theorem il_weak_extension_image_l (kp : M.Models KP) (kn : N.Models KP)
    (wf : _root_.WellFounded M.mem) (wn : _root_.WellFounded N.mem)
    (j : M.Domain → N.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x)
    (B : M.Domain) (G : N.Domain → Prop) :
    let E := ext_structure_l (il_weak_names_l kp wf B) (G ∘ j)
    let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
    ∃ k : E.Domain → F.Domain, Function.Injective k ∧
      (∀ a x, F.mem x (k a) ↔ ∃ b, E.mem b a ∧ k b = x) ∧ ∀ a, (k a).val = a.val := by
  let E := ext_structure_l (il_weak_names_l kp wf B) (G ∘ j)
  let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
  have empty {L : Structure.{u}} (k : L.Models KP) (P : L.Domain) : ∃ t, Name_d L P t := by
    obtain ⟨z,hz⟩ := KP.exists_empty k
    exact ⟨z,name_empty_l L (KP.exists_pair k) P z hz⟩
  have lift (a : E.Domain) : Ext_l (il_weak_names_l kn wn (j B)) G a.val := by
    obtain ⟨t,tx⟩ := (ext_iff_l M wf (ground_setlike_l M) B (empty kp B) (G ∘ j) a.val).mp a.property
    exact (ext_iff_l N wn (ground_setlike_l N) (j B) (empty kn (j B)) G a.val).mpr
      ⟨j t,weak_val_image_l kp kn.1 wf wn j ji jf tx⟩
  let k (a : E.Domain) : F.Domain := ⟨a.val,lift a⟩
  refine ⟨k,fun _ _ h => Subtype.ext (congrArg (fun x : F.Domain => x.val) h),?_,fun _ => rfl⟩
  intro a x
  constructor
  · intro hx
    exact ⟨⟨x.val,ext_transitive_l (il_weak_names_l kp wf B) (G ∘ j) a.property hx⟩,hx,Subtype.ext rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact hb

end YesMetaZFC.SetTheory.Ideal
