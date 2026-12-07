import YesMetaZFC.Model.Forcing.Ground.NameComparison
import YesMetaZFC.Model.Forcing.Ground.Graph

/-! # 同一滤子下弱名称的实际求值保持 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.InnerModel SmallGraph
universe u
variable {M N : Structure.{u}} (kp : M.Models KP) (ext : Extensional N)
variable (wf : _root_.WellFounded M.mem) (wn : _root_.WellFounded N.mem)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (full : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
include kp ext wf wn ei full

/-- 沿成员满映射搬运实际名称，再用同一滤子读值。
    较大模型对旧名字的每条边都回到原支持，因此求值在同一小图宇宙逐点相等。 -/
theorem weak_val_image_l {B t : M.Domain} {G : N.Domain → Prop} {x : SG_set.{u}}
    (val : Val_d M B (G ∘ e) t x) : Val_d N (e B) G (e t) x := by
  have lift {t : M.Domain} (h : Name_d M B t) : Name_d N (e B) (e t) := by
    obtain_dep ⟨S,tS,hS⟩ := h
    exact ⟨e S,(full S (e t)).mpr ⟨t,tS,rfl⟩,(image_supp_l kp ext e ei full).mp hS⟩
  have step (t : M.Domain) (acc : Acc (Relation.TransGen M.mem) t) :
      ∀ x : SG_set.{u}, Val_d M B (G ∘ e) t x → Val_d N (e B) G (e t) x := by
    induction acc with
    | intro t _ ih =>
      intro x tx
      have nt : Name_d M B t := tx.elim fun _ h => h.1.1
      obtain_dep ⟨y,ty,_⟩ := val_exists_unique_l N wn (ground_setlike_l N) (e B) G (lift nt)
      have entry s p := image_entry_iff_l e ei full (KP.exists_pair kp) ext s p t
      have eq : y = x := by
        apply SG_set.ext
        intro z
        constructor
        · intro hz
          obtain_dep ⟨s,p,sp,hp,sz⟩ := (val_mem_l N ty).mp hz
          have rows q (hq : M.mem q t) : ∃ s p, KPair_d M q s p := by
            obtain_dep ⟨S,tS,hS⟩ := nt
            obtain_dep ⟨s,p,c,_,_⟩ := hS t tS q hq
            exact ⟨s,p,c⟩
          obtain_dep ⟨s,p,hsp,rfl,rfl⟩ := (image_entries_l e full rows s p).mp sp
          obtain_dep ⟨w,sw,_⟩ := val_exists_unique_l M wf (ground_setlike_l M) B (G ∘ e) (name_entry_l M nt hsp).1
          have a := ih s (entry_descent_l M hsp) w sw
          exact val_unique_l a sz ▸ (val_mem_l M tx).mpr ⟨s,p,hsp,hp,sw⟩
        · intro hz
          obtain_dep ⟨s,p,sp,hp,sz⟩ := (val_mem_l M tx).mp hz
          exact (val_mem_l N ty).mpr ⟨e s,e p,(entry s p).mp sp,hp,ih s (entry_descent_l M sp) z sz⟩
      exact eq ▸ ty
  exact step t (wf.apply t).transGen x val

omit kp ext ei in
/-- 两个地面的真成员坍塌经过原满成员嵌入后逐点相等。 -/
theorem weak_ground_value_image_l (a : M.Domain) : ground_map_l M wf a = ground_map_l N wn (e a) := by
  induction a using wf.induction with
  | h a ih =>
    apply SG_set.ext
    intro x
    rw [ground_map_full_l,ground_map_full_l]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨e b,(full a _).mpr ⟨b,hb,rfl⟩,(ih b hb).symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨c,hc,rfl⟩ := (full a b).mp hb
      exact ⟨c,hc,ih c hc⟩

end YesMetaZFC.Model.Forcing.Internal
