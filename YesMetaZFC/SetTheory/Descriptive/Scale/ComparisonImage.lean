import YesMetaZFC.SetTheory.Descriptive.Scale.WordImage
open scoped YesMetaZFC.Tactic.Slim

/-! # 最小前缀和严格比较的绝对性 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF) (e : M.Domain → N.Domain)
  (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include ZN ei ef

theoremₛ ok_lt_image_l {s t} (fs : M.IsSetRelation I s) (ft : M.IsSetRelation I t) :
    Ok_lt_d s t ↔ Ok_lt_d (e s) (e t) := by
  have edge := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have mem {a b} := @image_member_l M N e ei ef a b
  constructor
  · rintro ⟨i,a,ia,same,lower⟩
    refine ⟨e i,e a,(edge _ _ _).mp ia,fun j ji c jc => ?_,fun b ib => ?_⟩
    · obtain ⟨j,c,hjc,rfl,rfl⟩ := (image_entries_l e ef fs _ _).mp jc
      exact (edge _ _ _).mp (same j (mem.mp ji) c hjc)
    · obtain ⟨j,b,jb,eq,rfl⟩ := (image_entries_l e ef ft _ _).mp ib
      obtain rfl := ei eq
      exact mem.mpr (lower b jb)
  · rintro ⟨i,a,ia,same,lower⟩
    obtain ⟨i,a,ha,rfl,rfl⟩ := (image_entries_l e ef fs _ _).mp ia
    exact ⟨i,a,ha,fun j ji c jc => (edge _ _ _).mpr (same _ (mem.mpr ji) _ ((edge _ _ _).mp jc)),
      fun b ib => mem.mp (lower _ ((edge _ _ _).mp ib))⟩

variable {ω θ Y F T n x y t : M.Domain} (hw : M.IsOmega ω) (wn : N.IsOmega (e ω))
  (dc : Dc_d I ω) (pair : M.IsCartesianProduct I Y ω θ)
  (space : Fseq_space_d I ω Y F) (tree : Tree_d F T) (hn : M.mem n ω)
include hw wn dc pair space tree hn

theoremₛ sm_first_image_l (fx : Fn0_d ω ω x) (ft : Fn0_d n θ t) :
    Sm_first_d ω θ Y F T n x t ↔ Sm_first_d (e ω) (e θ) (e Y) (e F) (e T) (e n) (e x) (e t) := by
  let k := ZF.modelsKP Z
  have word {s} := sm_word_image_l Z ZN e ei ef hw wn dc pair space tree hn fx (t := s)
  have lt {s} (f : Fn0_d n θ s) :=
    ok_lt_image_l Z ZN e ei ef (fn0_function_l k f).1.1 (fn0_function_l k ft).1.1
  constructor
  · rintro ⟨h,least⟩
    refine ⟨(word ft).mp h,fun s hs less => ?_⟩
    obtain ⟨m,u,_,fu,mn,rfl⟩ := image_finite_function_pull_l Z ZN e ei ef hw wn
      ((image_member_l e ei ef).mpr hn) (fn0_function_l (ZF.modelsKP ZN) hs.1)
    obtain rfl := ei mn
    have uf := fn0_of_function_l k fu
    exact least u ((word uf).mpr hs) ((lt uf).mpr less)
  · rintro ⟨h,least⟩
    exact ⟨(word ft).mpr h,fun u hu low => least (e u) ((word hu.1).mp hu) ((lt hu.1).mp low)⟩

theoremₛ sm_less_image_l (fx : Fn0_d ω ω x) (fy : Fn0_d ω ω y) :
    Sm_less_d ω θ Y F T n x y ↔ Sm_less_d (e ω) (e θ) (e Y) (e F) (e T) (e n) (e x) (e y) := by
  let k := ZF.modelsKP Z
  have least {r s} := sm_first_image_l Z ZN e ei ef hw wn dc pair space tree hn (x := r) (t := s)
  have lt {s t} (f : Fn0_d n θ s) (g : Fn0_d n θ t) :=
    ok_lt_image_l Z ZN e ei ef (fn0_function_l k f).1.1 (fn0_function_l k g).1.1
  have pull {s} (f : Fn0_d (e n) (e θ) s) : ∃ u, Fn0_d n θ u ∧ e u = s := by
    obtain ⟨m,u,_,fu,mn,eq⟩ := image_finite_function_pull_l Z ZN e ei ef hw wn
      ((image_member_l e ei ef).mpr hn) (fn0_function_l (ZF.modelsKP ZN) f)
    obtain rfl := ei mn
    exact ⟨u,fn0_of_function_l k fu,eq⟩
  constructor
  · rintro ⟨s,t,sx,ty,st⟩
    exact ⟨e s,e t,(least fx sx.1.1).mp sx,(least fy ty.1.1).mp ty,(lt sx.1.1 ty.1.1).mp st⟩
  · rintro ⟨s,t,sx,ty,st⟩
    obtain ⟨s,fs,rfl⟩ := pull sx.1.1
    obtain ⟨t,ft,rfl⟩ := pull ty.1.1
    exact ⟨s,t,(least fx fs).mpr sx,(least fy ft).mpr ty,(lt fs ft).mpr st⟩

end YesMetaZFC.SetTheory.Descriptive
