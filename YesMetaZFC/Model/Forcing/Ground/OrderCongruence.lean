import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.Forcing.Truth.OrderCongruence

/-! # 改写条件域外条目时，实际扩张保留同一地面 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory
universe u
variable {M : Structure.{u}} {B R S z : M.Domain} {G : M.Domain → Prop}

/-- 条件域内逐边等价时，名称商同构逐个固定地面检查值，名称代表元也保持。 -/
theorem extension_order_congr_l (Z : M.Models ZF)
    (rel : ∀ p q, M.mem p B → M.mem q B → (Entry_d M p q R ↔ Entry_d M p q S)) :
    Miso_over_d (extension_l M Z B R z G) (extension_l M Z B S z G)
      (Gval_d M B R z G) (Gval_d M B S z G) := by
  let E := extension_l M Z B R z G
  let F := extension_l M Z B S z G
  have eq (s t : {s // Name_d M B s}) : Name_eq_d M B R z G s t ↔ Name_eq_d M B S z G s t :=
    exists_congr fun _ => and_congr_right fun _ => eq_force_order_l rel Z s.property t.property
  let f : E.Domain → F.Domain := Quot.lift (fun s => Quot.mk _ s) (fun s t h => Quot.sound ((eq s t).mp h))
  let g : F.Domain → E.Domain := Quot.lift (fun s => Quot.mk _ s) (fun s t h => Quot.sound ((eq s t).mpr h))
  have left : Function.LeftInverse g f := by
    intro x
    induction x using Quot.inductionOn with | _ s => rfl
  have right : Function.RightInverse g f := by
    intro x
    induction x using Quot.inductionOn with | _ s => rfl
  have same (s : M.Domain) (x : E.Domain) : Qval_d M B R z G s x ↔ Qval_d M B S z G s (f x) := by
    constructor
    · rintro ⟨hs,rfl⟩
      exact ⟨hs,rfl⟩
    · rintro ⟨hs,h⟩
      exact ⟨hs,left.injective h⟩
  refine ⟨f,fun x y => ?_,left.injective,right.surjective,fun a x => ?_⟩
  · change qmem_l x y ↔ qmem_l (f x) (f y)
    refine exists_congr fun s => exists_congr fun t => ?_
    refine ⟨fun ⟨hs,ht,p,hp,h⟩ => ⟨(same s x).mp hs,(same t y).mp ht,p,hp,
      (mem_force_order_l rel Z (qval_name_l hs) (qval_name_l ht)).mp h⟩,
      fun ⟨hs,ht,p,hp,h⟩ => ⟨(same s x).mpr hs,(same t y).mpr ht,p,hp,
      (mem_force_order_l rel Z (qval_name_l hs) (qval_name_l ht)).mpr h⟩⟩
  · exact exists_congr fun _ => exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => same s x

end YesMetaZFC.Model.Forcing.Internal
