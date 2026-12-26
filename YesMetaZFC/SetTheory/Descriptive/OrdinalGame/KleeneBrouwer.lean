import YesMetaZFC.SetTheory.Descriptive.OrdinalGame.Strategy
open scoped YesMetaZFC.Tactic.Slim

/-! # 有限序数串的 Kleene–Brouwer 比较

严格延长放在前面，分叉时小字母在前。所需的是任意两串可比，
以及无极小元的子集给出贯穿其前缀的分支。后一结论由逐位最小化取得。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Ok_lt_d / ok_lt_m (s t) in M :=
  ⟪∃ i a, Rd_entry_d(i,a,s) ∧ Alt_same_d(i,s,t) ∧ (∀ b, Rd_entry_d(i,b,t) → a ∈ b)⟫

set_predicate Ok_front_d / ok_front_m (T s) in M :=
  ⟪(∃ u ∈ T, s ⊆ u) ∧ ∀ v ∈ T, Ok_lt_d(v,s) → s ⊆ v⟫

variable {ω β Y T s t x y n m i : M.Domain} (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (space : Fseq_space_d I ω β Y)

theoremₛ ok_reverse_l (fn : M.IsSetFunctionFromTo I s n β) (ft : M.IsSetFunction I t)
    (sub : M.MemberSubset i n) (h : Alt_same_d i s t) : Alt_same_d i t s := by
  intro j hj v jv
  obtain ⟨a,_,ja⟩ := fn.2.2 j (sub j hj)
  exact ft.2 j a v (h j hj a ja) jv ▸ ja

theoremₛ ok_distinct_l (fn : M.IsSetFunctionFromTo I s n β)
    (ft : M.IsSetFunctionFromTo I t m β) (ob : M.IsOrdinal β) (on' : M.IsOrdinal n)
    (no : ¬ M.MemberSubset s t) : Ok_lt_d s t ∨ Ok_lt_d t s := by
  letₛ D := ⟪i ∈ n | ∃ a, Rd_entry_d(i,a,s) ∧ ¬ Rd_entry_d(i,a,t)⟫
  have ne : ∃ i, M.mem i D := by
    apply Classical.byContradiction
    intro empty
    apply no
    have same : Alt_same_d n s t :=
      fun i hi a h => Classical.byContradiction fun bad => empty ⟨i,(hD i).mpr ⟨hi,a,h,bad⟩⟩
    exact same.prefix_l Z fn (fun _ h => h)
  obtain ⟨i,hi,min⟩ := KP.mem_minimal_exists_d k ne
  obtain ⟨hn,a,ia,fail⟩ := (hD i).mp hi
  have sub := on'.transitive _ hn
  have same : Alt_same_d i s t := fun j ji v jv => Classical.byContradiction fun h =>
    min j ((hD j).mpr ⟨sub _ ji,v,jv,h⟩) ji
  by_cases ex : ∃ b, Rd_entry_d i b t
  · obtain ⟨b,ib⟩ := ex
    rcases ob.compare_eq_l Z.1 (fn.output_mem_of_pairMember ia) (ft.output_mem_of_pairMember ib) with eq | ab | ba
    · exact (fail (eq.symm ▸ ib)).elim
    · exact Or.inl ⟨i,a,ia,same,fun u iu => ft.1.2 i b u ib iu ▸ ab⟩
    · exact Or.inr ⟨i,b,ib,ok_reverse_l Z fn ft.1 sub same,fun u iu => fn.1.2 i a u ia iu ▸ ba⟩
  · exact Or.inl ⟨i,a,ia,same,fun b h => (ex ⟨b,h⟩).elim⟩

include hw ob space in
theoremₛ ok_relation_l : ∃ R, Ko_total_d Y R ∧
    ∀ s t, Rd_entry_d s t R ↔ M.mem s Y ∧ M.mem t Y ∧ Ok_lt_d s t := by
  obtainₛ R,rel,read := ⟪s, t ∈ Y | Ok_lt_d(s,t)⟫ using I
  refine ⟨R,fun s hs t ht => ?_,read⟩
  obtain ⟨n,hn,fs⟩ := (space s).mp hs
  obtain ⟨m,hm,ft⟩ := (space t).mp ht
  by_cases sub : M.MemberSubset s t
  · by_cases rev : M.MemberSubset t s
    · exact Or.inl (Z.1.eq_of_same_members _ _ fun p => ⟨sub p,rev p⟩)
    · exact Or.inr ((ok_distinct_l Z ft fs ob ((hw.isOrdinal k).mem hm) rev).elim
        (fun h => Or.inr ((read t s).mpr ⟨ht,hs,h⟩)) (fun h => Or.inl ((read s t).mpr ⟨hs,ht,h⟩)))
  · exact Or.inr ((ok_distinct_l Z fs ft ob ((hw.isOrdinal k).mem hn) sub).imp
      (fun h => (read s t).mpr ⟨hs,ht,h⟩) (fun h => (read t s).mpr ⟨ht,hs,h⟩))

theoremₛ ok_extend_l (fs : M.IsSetFunctionFromTo I s n β)
    (ft : M.IsSetFunctionFromTo I t m β) (st : M.MemberSubset s t) (nm : M.mem n m) : Ok_lt_d t s := by
  obtain ⟨a,_,na⟩ := ft.2.2 n nm
  exact ⟨n,a,na,Alt_same_d.of_prefix_l Z fs ft.1 st (fun _ h => h),
    fun _ h => (KP.mem_irrefl_d k n (fs.input_mem_of_pairMember h)).elim⟩

include hw space
variable (sub : M.MemberSubset T Y) (down : ∀ v, M.mem v T → ∃ w, M.mem w T ∧ Ok_lt_d w v)
include sub down

theoremₛ Ok_front_d.next_l (h : Ok_front_d T s) (hn : M.mem n ω) (fs : M.IsSetFunctionFromTo I s n β) :
    ∃ v, M.mem v T ∧ M.MemberSubset s v ∧ ∃ a, M.mem a β ∧ Rd_entry_d n a v := by
  have grow v (hv : M.mem v T) (sv : M.MemberSubset s v) (ne : s ≠ v) :
      ∃ a, M.mem a β ∧ Rd_entry_d n a v := by
    obtain ⟨m,hm,fv⟩ := (space v).mp (sub v hv)
    rcases (hw.isOrdinal k).compare_eq_l Z.1 hn hm with eq | nm | mn
    · subst m
      exact (ne (((ds_restrict_iff_l I fs fv.1).mpr sv).eq Z.1
        ((ds_restrict_iff_l I fv fv.1).mpr (fun _ h => h)))).elim
    · exact fv.2.2 n nm
    · obtain ⟨a,_,ma⟩ := fs.2.2 m mn
      exact (KP.mem_irrefl_d k m (fv.input_mem_of_pairMember
        (show Rd_entry_d m a v from ma.elim fun p hp => ⟨p,hp.1,sv _ hp.2⟩))).elim
  obtain ⟨⟨v,hv,sv⟩,low⟩ := h
  by_cases eq : s = v
  · subst v
    obtain ⟨w,hw,lt⟩ := down s hv
    have ne : s ≠ w := by
      rintro rfl
      obtain ⟨i,a,ia,_,all⟩ := lt
      exact KP.mem_irrefl_d k a (all a ia)
    exact ⟨w,hw,low _ hw lt,grow w hw (low _ hw lt) ne⟩
  exact ⟨v,hv,sv,grow v hv sv eq⟩

theoremₛ Ok_front_d.advance_l (h : Ok_front_d T s) (hs : M.mem s Y) :
    ∃ t, M.mem t Y ∧ Ok_front_d T t ∧ Step_d I ω s t := by
  obtain ⟨n,hn,fs⟩ := (space s).mp hs
  obtain ⟨v,hv,sv,a,ha,na⟩ := h.next_l Z hw space sub down hn fs
  letₛ D := ⟪b ∈ β | ∃ w ∈ T, s ⊆ w ∧ Rd_entry_d(n,b,w)⟫
  obtain ⟨b,hb,min⟩ := KP.mem_minimal_exists_d k ⟨a,(hD a).mpr ⟨ha,v,hv,sv,na⟩⟩
  obtain ⟨bβ,w,hwt,sw,nb⟩ := (hD b).mp hb
  obtain ⟨m,t,hm,ft,end'⟩ := ZF.fseq_end_exists_l I Z hw hn fs bβ
  refine ⟨t,(space t).mpr ⟨m,hm,ft⟩,⟨⟨w,hwt,ds_append_sub_l I Z.1 fs end' sw nb⟩,?_⟩,b,end'⟩
  rintro u hu ⟨i,c,ic,agree,lt⟩
  obtain ⟨l,hl,fu⟩ := (space u).mp (sub u hu)
  have il := fu.input_mem_of_pairMember ic
  have back := ok_reverse_l Z fu ft.1 (((hw.isOrdinal k).mem hl).transitive _ il) agree
  have entry := end'.entries_l I Z.1 fs.2.1
  rcases (hw.isOrdinal k).compare_eq_l Z.1 ((hw.transitive k) l hl i il) hn with rfl | inn | ni
  · have su := back.prefix_l Z fs (end'.subset_l I)
    exact (min c ((hD c).mpr ⟨fu.output_mem_of_pairMember ic,u,hu,su,ic⟩)
      (lt b ((entry _ _).mpr (Or.inr ⟨rfl,rfl⟩)))).elim
  · have old : Ok_lt_d u s := by
      refine ⟨i,c,ic,fun j ji x jx => ?_,fun x ix => lt x ((entry _ _).mpr (Or.inl ix))⟩
      rcases (entry j x).mp (agree j ji x jx) with old | ⟨rfl,_⟩
      · exact old
      · exact (KP.mem_irrefl_d k i (((hw.isOrdinal k).mem ((hw.transitive k) l hl i il)).transitive _ ji _ inn)).elim
    obtain ⟨q,_,iq⟩ := fs.2.2 i inn
    have eq := fu.1.2 i c q ic (iq.elim fun p hp => ⟨p,hp.1,h.2 _ hu old _ hp.2⟩)
    exact (KP.mem_irrefl_d k c (eq.symm ▸ lt q ((entry _ _).mpr (Or.inl iq)))).elim
  · have shorter : Alt_same_d n t u := fun j hj => back j
      (((hw.isOrdinal k).mem ((hw.transitive k) l hl i il)).transitive _ ni _ hj)
    exact ds_append_sub_l I Z.1 fs end' (shorter.prefix_l Z fs (end'.subset_l I))
      (back n ni b ((entry _ _).mpr (Or.inr ⟨rfl,rfl⟩)))

theoremₛ ok_path_l (dc : Dc_d I ω) (ne : ∃ y, M.mem y T) :
    ∃ z, M.IsSetFunctionFromTo I z ω β ∧ ∀ n, M.mem n ω →
      ∃ s, M.IsSetFunctionFromTo I s n β ∧ M.MemberSubset s z ∧ ∃ u, M.mem u T ∧ M.MemberSubset s u := by
  letₛ P := ⟪s ∈ Y | Ok_front_d(T,s)⟫
  obtainₛ Q,rel,read := ⟪s, t ∈ P | Step_d(ω,s,t)⟫ using I
  obtain ⟨e,he,hw'⟩ := hw.1.1
  have ep : M.mem e P := (hP e).mpr ⟨(space e).mpr ⟨e,hw',ds_empty_fun_l I he⟩,
    ne.elim fun v h => ⟨v,h,fun y hy => (he y hy).elim⟩,fun _ _ _ y hy => (he y hy).elim⟩
  obtain ⟨G,fg,init,next⟩ := dc P Q e ep (by
    intro s hs
    obtain ⟨sy,front⟩ := (hP s).mp hs
    obtain ⟨t,ty,h,st⟩ := front.advance_l Z hw space sub down sy
    have tp := (hP t).mpr ⟨ty,h⟩
    exact ⟨t,tp,(read s t).mpr ⟨hs,tp,st⟩⟩)
  obtain ⟨z,fz,path⟩ := ds_path_run_l I Z hw (fun s hs => (space s).mp ((hP s).mp hs).1)
    fg he init fun i j s t succ is' jt => ((read s t).mp (next i j s t succ is' jt)).2.2
  refine ⟨z,fz,fun n hn => ?_⟩
  obtain ⟨s,hp,ns⟩ := fg.2.2 n hn
  exact ⟨s,(path n s ns).1,(path n s ns).2,((hP s).mp hp).2.1⟩

end YesMetaZFC.SetTheory.Descriptive
