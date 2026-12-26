import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ComparisonRecursion
open scoped YesMetaZFC.Tactic.Slim

/-! # 改动一位使递缩方程的答案翻转 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω B D o V X : M.Domain} (base : Baire_d I ω B) (empty : ∀ x, ¬ M.mem x o)
  (sol : Mm_solution_d CM ω B D o V)

/-- 在第 n 位将零换成非零，其余位置逐位相同。 -/
set_predicate Mm_flip_d / mm_flip_m (ω o n x y) in M using Z.1 :=
  ⟪Rd_entry_d(n,o,x) ∧ ¬ Rd_entry_d(n,o,y) ∧
    ∀ i ∈ ω, ¬ Formula.satisfies_extensionalEq_iff_eq(i,n) → ∀ a, Rd_entry_d(i,a,x) → Rd_entry_d(i,a,y)⟫

include base empty sol

theoremₛ Mm_solution_d.lip_l :
    ∀ n, M.mem n ω → ∀ X z w x y, M.mem X D → M.mem z B → M.mem w B →
      Mm_output_d V X z x → Mm_output_d V X w y → Alt_same_d n z w → Alt_same_d n x y := by
  have hw := base.1
  have k := ZF.modelsKP Z
  have ow := hw.isOrdinal k
  apply hw.induction
  · letₛ A := ⟪n ∈ ω | ∀ X z w x y, X ∈ D → z ∈ B → w ∈ B →
      Mm_output_d(V,X,z,x) → Mm_output_d(V,X,w,y) → Alt_same_d(n,z,w) → Alt_same_d(n,x,y)⟫
    exact ⟨A,hA⟩
  · exact fun _ he _ _ _ _ _ _ _ _ _ _ _ i hi => (he i hi).elim
  intro n hn ih m sm X z w x y xd zb wb zx wy agree
  have om := KP.successor_isOrdinal k (ow.mem hn) sm
  have om₀ := Structure.IsOrdinal.empty_mem_of_nonempty k om ⟨n,sm.predecessor_mem⟩ empty
  obtain ⟨a,t,_,ft,at₀⟩ := tail_omega_l I Z hw empty ((base.2 _).mp zb)
  obtain ⟨b,u,_,fu,bu⟩ := tail_omega_l I Z hw empty ((base.2 _).mp wb)
  have oa := agree o om₀ a ((at₀.2 _ _).mpr (.inl ⟨rfl,rfl⟩))
  obtain rfl := ((base.2 w).mp wb).1.2 _ _ _ oa ((bu.2 _ _).mpr (.inl ⟨rfl,rfl⟩))
  have tu : Alt_same_d n t u := by
    intro i hi c ic
    have iw := ow.transitive _ hn _ hi
    obtain ⟨j,sj,_⟩ := hw.1.2 _ iw
    have jn : M.MemberSubset j n := fun v hv => ((sj v).mp hv).elim
      (fun vi => (ow.mem hn).transitive _ hi _ vi) (fun eq => Z.1.eq_of_same_members v i eq ▸ hi)
    have jm : M.mem j m := (ordinal_subset_cases_l k (KP.successor_isOrdinal k (ow.mem iw) sj)
      (ow.mem hn) jn).elim (fun e => e.symm ▸ sm.predecessor_mem) (fun h => (sm j).mpr (.inl h))
    exact (bu.successor_l I Z hw empty iw sj).mp
      (agree _ jm _ ((at₀.successor_l I Z hw empty iw sj).mpr ic))
  obtain ⟨Y,f,g,yd,ff,fg,step⟩ := sol.step X xd
  have tb := (base.2 t).mpr ft
  have ub := (base.2 u).mpr fu
  obtain ⟨l,_,tl⟩ := sol.total _ _ yd tb
  obtain ⟨r,_,ur⟩ := sol.total _ _ yd ub
  have lr := ih Y t u l r yd tb ub tl ur tu
  have left := step _ _ _ _ _ zb tb at₀ zx tl
  have right := step _ _ _ _ _ wb ub bu wy ur
  intro i hi
  have inside : M.mem i ω ∧ M.MemberSubset i n := by
    rcases (sm i).mp hi with h | e
    · exact ⟨ow.transitive _ hn _ h,(ow.mem hn).transitive _ h⟩
    · exact ⟨(Z.1.eq_of_same_members i n e).symm ▸ hn,fun v hv => (e v).mp hv⟩
  have before : Alt_same_d i l r := fun j hj => lr j (inside.2 _ hj)
  by_cases h : a = o
  · exact ff.2.1 l x r y (left.1 h) (right.1 h) i inside.1 before
  · exact fg.2.1 l x r y (left.2 h) (right.2 h) i inside.1 before

theoremₛ Mm_solution_d.flip_l :
    ∀ n, M.mem n ω → ∀ X z w x y, M.mem X D → M.mem z B → M.mem w B →
      Mm_output_d V X z x → Mm_output_d V X w y → Mm_flip_d ω o n z w →
      (M.mem x X ↔ ¬ M.mem y X) := by
  have hw := base.1
  have k := ZF.modelsKP Z
  have ow := hw.isOrdinal k
  apply hw.induction
  · letₛ A := ⟪n ∈ ω | ∀ X z w x y, X ∈ D → z ∈ B → w ∈ B →
      Mm_output_d(V,X,z,x) → Mm_output_d(V,X,w,y) → Mm_flip_d(ω,o,n,z,w) → (x ∈ X ↔ y ∉ X)⟫
    exact ⟨A,hA⟩
  · intro n he X z w x y xd zb wb zx wy flip
    have eq := Z.1.eq_of_same_members n o (fun i => iff_of_false (he i) (empty i))
    subst n
    obtain ⟨a,t,_,ft,at₀⟩ := tail_omega_l I Z hw empty ((base.2 _).mp zb)
    obtain ⟨b,u,_,fu,bu⟩ := tail_omega_l I Z hw empty ((base.2 _).mp wb)
    have ao := ((base.2 z).mp zb).1.2 _ _ _ ((at₀.2 _ a).mpr (.inl ⟨rfl,rfl⟩)) flip.1
    have bo : b ≠ o := fun e => flip.2.1 ((bu.2 _ _).mpr (.inl ⟨rfl,e.symm⟩))
    have tu : t = u := by
      apply (fn0_of_function_l k ft).ext_l Z.1 (fn0_of_function_l k fu)
      intro i iw
      obtain ⟨j,sj,jw⟩ := hw.1.2 _ iw
      obtain ⟨c,_,ic⟩ := ft.2.2 i iw
      exact ⟨c,ic,(bu.successor_l I Z hw empty iw sj).mp (flip.2.2 j jw
        (fun e => empty i (e ▸ sj.predecessor_mem)) c ((at₀.successor_l I Z hw empty iw sj).mpr ic))⟩
    subst u
    obtain ⟨Y,f,g,yd,ff,fg,step⟩ := sol.step X xd
    have tb := (base.2 t).mpr ft
    obtain ⟨v,_,tv⟩ := sol.total _ _ yd tb
    have left : M.mem x X ↔ M.mem v Y := ff.2.2 _ _ ((step _ _ _ _ _ zb tb at₀ zx tv).1 ao)
    have right : M.mem y X ↔ ¬ M.mem v Y := fg.2.2 _ _ ((step _ _ _ _ _ wb tb bu wy tv).2 bo)
    exact left.trans ((not_congr right).trans Classical.not_not).symm
  intro n hn ih m sm X z w x y xd zb wb zx wy flip
  obtain ⟨a,t,_,ft,at₀⟩ := tail_omega_l I Z hw empty ((base.2 _).mp zb)
  obtain ⟨b,u,_,fu,bu⟩ := tail_omega_l I Z hw empty ((base.2 _).mp wb)
  have ow₀ := ((base.2 z).mp zb).input_mem_of_pairMember ((at₀.2 o a).mpr (.inl ⟨rfl,rfl⟩))
  have oa := flip.2.2 o ow₀ (fun e => empty n (e.symm ▸ sm.predecessor_mem)) a
    ((at₀.2 _ _).mpr (.inl ⟨rfl,rfl⟩))
  obtain rfl := ((base.2 w).mp wb).1.2 _ _ _ oa ((bu.2 _ _).mpr (.inl ⟨rfl,rfl⟩))
  have tu : Mm_flip_d ω o n t u := by
    refine ⟨(at₀.successor_l I Z hw empty hn sm).mp flip.1,
      fun h => flip.2.1 ((bu.successor_l I Z hw empty hn sm).mpr h),?_⟩
    intro i iw ne c ic
    obtain ⟨j,sj,jw⟩ := hw.1.2 _ iw
    have jm : j ≠ m := fun e => ne (sj.predecessor_eq Z.1 (ow.mem iw) (e.symm ▸ sm))
    exact (bu.successor_l I Z hw empty iw sj).mp
      (flip.2.2 _ jw jm _ ((at₀.successor_l I Z hw empty iw sj).mpr ic))
  obtain ⟨Y,f,g,yd,ff,fg,step⟩ := sol.step X xd
  have tb := (base.2 t).mpr ft
  have ub := (base.2 u).mpr fu
  obtain ⟨l,_,tl⟩ := sol.total _ _ yd tb
  obtain ⟨r,_,ur⟩ := sol.total _ _ yd ub
  have lr := ih Y t u l r yd tb ub tl ur tu
  have left := step _ _ _ _ _ zb tb at₀ zx tl
  have right := step _ _ _ _ _ wb ub bu wy ur
  by_cases h : a = o
  · have x₀ : M.mem x X ↔ M.mem l Y := ff.2.2 _ _ (left.1 h)
    have y₀ : M.mem y X ↔ M.mem r Y := ff.2.2 _ _ (right.1 h)
    exact x₀.trans (lr.trans (not_congr y₀).symm)
  · have x₀ : M.mem x X ↔ ¬ M.mem l Y := fg.2.2 _ _ (left.2 h)
    have y₀ : M.mem y X ↔ ¬ M.mem r Y := fg.2.2 _ _ (right.2 h)
    exact x₀.trans ((not_congr lr).trans (not_congr y₀).symm)

/-- 固定起始集合，递缩解的对应一行是非扩张函数。 -/
theoremₛ Mm_solution_d.payoff_l {δ} (s : Nat → M.Domain) (onto : Function.Surjective s)
    (xd : M.mem X D) (stage : Tc_stage_d I ω δ X) :
    ∃ A, M.MemberSubset A B ∧ Tc_stage_d I ω δ A ∧
      ∀ n z w, M.mem n ω → M.mem z B → M.mem w B → Mm_flip_d ω o n z w →
        (M.mem z A ↔ ¬ M.mem w A) := by
  obtainₛ f,fn,read := ⟪z ∈ B ↦ y ∈ B | Mm_output_d(V,X,z,y)⟫ using I
  case total => exact fun z zb => (sol.total X z xd zb).imp fun _ h => h.2
  case unique => exact fun z _ y v => sol.unique X z y v
  case bound => exact fun z y _ => sol.typed X z y
  obtain ⟨F,space⟩ := ZF.fseq_space_exists_l I Z base.1 ω
  have cont : Cont_d I F B f := by
    refine ⟨fn,?_⟩
    intro z x r zx rf rx
    obtain ⟨n,nw,fr⟩ := (space r).mp rf
    have fz := (base.2 z).mp (fn.input_mem_of_pairMember zx)
    obtain ⟨t,ft,cut,_⟩ := ds_prefix_l I Z base.1 fz nw
    have tz := (ds_restrict_iff_l I ft fz.1).mp cut
    refine ⟨t,(space _).mpr ⟨n,nw,ft⟩,tz,fun w y wy tw => ?_⟩
    obtain ⟨zb,hx⟩ := (read _ _).mp zx
    obtain ⟨wb,hy⟩ := (read _ _).mp wy
    exact (sol.lip_l CM base empty n nw X z w x y xd zb wb hx hy
      (Alt_same_d.of_prefix_l Z ft fz.1 tz tw)).prefix_l Z fr rx
  obtain ⟨A,pre⟩ := ip_exists_l I Z B f X
  have law z x := @ip_mem_l _ _ I B f X A z x fn pre
  refine ⟨A,fun z hz => ((pre _).mp hz).1,stage.preimage_l CM s onto base space cont law,?_⟩
  intro n z w nw zb wb flip
  obtain ⟨x,_,zx⟩ := fn.2.2 _ zb
  obtain ⟨y,_,wy⟩ := fn.2.2 _ wb
  rw [law _ _ zx,law _ _ wy]
  exact sol.flip_l CM base empty n nw X z w x y xd zb wb ((read _ _).mp zx).2 ((read _ _).mp wy).2 flip

end YesMetaZFC.SetTheory.LargeCardinal
