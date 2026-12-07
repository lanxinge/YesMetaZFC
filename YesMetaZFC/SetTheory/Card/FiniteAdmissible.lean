import YesMetaZFC.SetTheory.Ord.Code.NaturalReflection
import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.SetTheory.InnerModel.Recursion.LocalExtend

/-! # 良基 KP 中有限集合的实际列与计数图 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

theorem kp_finite_empty_l {ω A : M.Domain} (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x A) :
    Finite_d I ω A := by
  obtain_dep ⟨n,_,nw⟩ := hw.1.1
  refine ⟨n,nw,A,fn0_function_l K ⟨fun p hp => (empty p hp).elim,
    fun p hp => (empty p hp).elim,fun p hp => (empty p hp).elim⟩,?_⟩
  rintro a b x ⟨p,_,hp⟩ _
  exact (empty p hp).elim

/-- 旧计数图保留，新增元素只占用原有限界的末位。 -/
theorem kp_finite_insert_l {ω A B a : M.Domain} (hw : M.IsOmega ω) (fA : Finite_d I ω A)
    (ins : ∀ x, M.mem x B ↔ M.mem x A ∨ x = a) : Finite_d I ω B := by
  classical
  by_cases aa : M.mem a A
  · have e := K.1.eq_of_same_members A B fun x => ⟨fun h => (ins x).mpr (.inl h),
      fun h => ((ins x).mp h).elim id (fun e => e.symm ▸ aa)⟩
    exact e ▸ fA
  obtain_dep ⟨n,nw,F,f⟩ := fA
  obtain_dep ⟨s,hs,sw⟩ := hw.1.2 n nw
  obtain_dep ⟨p,tag⟩ := (kp_pair_l K).total a n
  obtain_dep ⟨G,g⟩ := KP.exists_insert K F p
  have read := rd_entry_insert_l g tag
  have nf x (hx : M.mem x n) := (hs x).mpr (.inl hx)
  have no {x} (h : Rd_entry_d x n F) := KP.mem_irrefl_d K n (f.1.output_mem_of_pairMember h)
  refine ⟨s,sw,G,fn0_function_l K ⟨?_,?_,?_⟩,?_⟩
  · intro q qG
    rcases (g q).mp qG with qF | rfl
    · obtain_dep ⟨x,xA,y,yn,pair⟩ := (fn0_of_function_l K f.1).1 q qF
      exact ⟨x,(ins x).mpr (.inl xA),y,nf y yn,pair⟩
    · exact ⟨a,(ins a).mpr (.inr rfl),n,hs.predecessor_mem,tag⟩
  · intro x xB
    rcases (ins x).mp xB with xA | rfl
    · obtain_dep ⟨y,yn,xy⟩ := f.1.2.2 x xA
      exact ⟨y,nf y yn,(read x y).mpr (.inl xy)⟩
    · exact ⟨n,hs.predecessor_mem,(read _ n).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro x _ y _ z _ xy xz
    rcases (read x y).mp xy with a₀ | ⟨xa,yn⟩ <;> rcases (read x z).mp xz with b₀ | ⟨xa,zn⟩
    · exact f.1.1.2 x y z a₀ b₀
    · exact (aa (xa ▸ f.1.input_mem_of_pairMember a₀)).elim
    · exact (aa (xa ▸ f.1.input_mem_of_pairMember b₀)).elim
    · exact yn.trans zn.symm
  · intro x y z xz yz
    rcases (read x z).mp xz with a₀ | ⟨xa,zn⟩ <;> rcases (read y z).mp yz with b₀ | ⟨ya,zn⟩
    · exact f.2 x y z a₀ b₀
    · exact (no (zn ▸ a₀)).elim
    · exact (no (zn ▸ b₀)).elim
    · exact xa.trans ya.symm

/-- 精确列出成员便能在 KP 内形成其有限性见证。 -/
theorem kp_finite_of_list_l {ω : M.Domain} (hw : M.IsOmega ω) (L : List M.Domain) :
    ∃ A, Finite_d I ω A ∧ ∀ x, M.mem x A ↔ x ∈ L := by
  induction L with
  | nil =>
    obtain_dep ⟨A,empty⟩ := KP.exists_empty K
    exact ⟨A,kp_finite_empty_l K hw empty,fun x => iff_of_false (empty x) List.not_mem_nil⟩
  | cons a L ih =>
    obtain_dep ⟨A,f,h⟩ := ih
    obtain_dep ⟨B,ins⟩ := KP.exists_insert K A a
    exact ⟨B,kp_finite_insert_l K hw f ins,fun x =>
      ((ins x).trans (or_congr_left (h x))).trans (or_comm.trans List.mem_cons.symm)⟩

/-- 以实际内部计数图拉回自然数的有限成员表。 -/
theorem kp_finite_list_l (wf : WellFounded M.mem) {ω A : M.Domain} (hw : M.IsOmega ω)
    (f : Finite_d I ω A) : ∃ L : List M.Domain, ∀ x, M.mem x A ↔ x ∈ L := by
  classical
  obtain_dep ⟨n,nw,F,fn⟩ := f
  obtain_dep ⟨L,mem⟩ := kp_natural_list_l K wf hw n nw
  have inv (Q : List M.Domain) : ∃ D : List M.Domain, ∀ x, x ∈ D ↔ ∃ j ∈ Q, Rd_entry_d x j F := by
    induction Q with
    | nil => exact ⟨[],by simp⟩
    | cons j Q ih =>
      obtain_dep ⟨D,hD⟩ := ih
      by_cases h : ∃ x, Rd_entry_d x j F
      · obtain_dep ⟨x,hx⟩ := h
        refine ⟨x :: D,fun v => ⟨?_,?_⟩⟩
        · intro hv
          rcases List.mem_cons.mp hv with rfl | h
          · exact ⟨j,List.mem_cons_self ..,hx⟩
          · obtain_dep ⟨i,iQ,vi⟩ := (hD v).mp h
            exact ⟨i,List.mem_cons_of_mem _ iQ,vi⟩
        · rintro ⟨i,ih,vi⟩
          rcases List.mem_cons.mp ih with rfl | iQ
          · exact List.mem_cons.mpr (.inl (fn.2 v x _ vi hx))
          · exact List.mem_cons_of_mem _ ((hD v).mpr ⟨i,iQ,vi⟩)
      · refine ⟨D,fun v => (hD v).trans ⟨?_,?_⟩⟩
        · rintro ⟨i,iQ,vi⟩
          exact ⟨i,List.mem_cons_of_mem _ iQ,vi⟩
        · rintro ⟨i,ih,vi⟩
          rcases List.mem_cons.mp ih with rfl | iQ
          · exact (h ⟨v,vi⟩).elim
          · exact ⟨i,iQ,vi⟩
  obtain_dep ⟨D,hD⟩ := inv L
  exact ⟨D,fun x => ⟨fun xA => by
    obtain_dep ⟨i,hi,xi⟩ := fn.1.2.2 x xA
    exact (hD x).mpr ⟨i,(mem i).mp hi,xi⟩,
    fun h => ((hD x).mp h).elim fun _ hi => fn.1.input_mem_of_pairMember hi.2⟩⟩

theorem kp_finite_union_l (wf : WellFounded M.mem) {ω A B C : M.Domain} (hw : M.IsOmega ω)
    (f : Finite_d I ω A) (g : Finite_d I ω B) (u : ∀ x, M.mem x C ↔ M.mem x A ∨ M.mem x B) :
    Finite_d I ω C := by
  obtain_dep ⟨L,hL⟩ := kp_finite_list_l K wf hw f
  obtain_dep ⟨Q,hQ⟩ := kp_finite_list_l K wf hw g
  obtain_dep ⟨D,d,hD⟩ := kp_finite_of_list_l K hw (L ++ Q)
  have e := K.1.eq_of_same_members D C fun x =>
    (hD x).trans (List.mem_append.trans ((or_congr (hL x) (hQ x)).symm.trans (u x).symm))
  exact e ▸ d

include K in
/-- 有限表中出现的自然数有同一个严格自然数上界。 -/
theorem kp_list_omega_bound_l {ω : M.Domain} (hw : M.IsOmega ω) (L : List M.Domain) :
    ∃ n, M.mem n ω ∧ ∀ a ∈ L, M.mem a ω → M.mem a n := by
  classical
  have ow := hw.isOrdinal K
  induction L with
  | nil =>
    obtain_dep ⟨z,_,zw⟩ := hw.1.1
    exact ⟨z,zw,fun _ h => (List.not_mem_nil h).elim⟩
  | cons a L ih =>
    obtain_dep ⟨b,bw,h⟩ := ih
    by_cases aw : M.mem a ω
    · obtain_dep ⟨t,tw,at',bt⟩ : ∃ t, M.mem t ω ∧ M.mem a t ∧ M.MemberSubset b t := by
        rcases ow.wellOrder.linear.compare a aw b bw with eq | ab | ba
        · obtain_dep ⟨c,s,cw⟩ := hw.1.2 b bw
          have e := K.1.eq_of_same_members a b eq
          exact ⟨c,cw,e.symm ▸ s.predecessor_mem,fun x xb => (s x).mpr (.inl xb)⟩
        · exact ⟨b,bw,ab,fun _ h => h⟩
        · obtain_dep ⟨c,s,cw⟩ := hw.1.2 a aw
          exact ⟨c,cw,s.predecessor_mem,fun x xb => (s x).mpr (.inl ((ow.mem aw).transitive b ba x xb))⟩
      refine ⟨t,tw,fun x hx xw => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact at'
      · exact bt x (h x hx xw)
    · refine ⟨b,bw,fun x hx xw => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (aw xw).elim
      · exact h x hx xw

include K in
/-- 一个实际有限表的全部子集也可逐个列出。这里只作有限插入与删除。 -/
theorem kp_subset_list_l (L : List M.Domain) :
    ∃ Q : List M.Domain, ∀ s, s ∈ Q ↔ ∀ x, M.mem x s → x ∈ L := by
  classical
  induction L with
  | nil =>
    obtain_dep ⟨z,empty⟩ := KP.exists_empty K
    refine ⟨[z],fun s => ⟨?_,?_⟩⟩
    · intro h x xs
      have e := List.mem_singleton.mp h
      exact (empty x (e ▸ xs)).elim
    · intro h
      exact List.mem_singleton.mpr (K.1.eq_of_same_members s z fun x =>
        iff_of_false (fun xs => List.not_mem_nil (h x xs)) (empty x))
  | cons a L ih =>
    obtain_dep ⟨Q,hQ⟩ := ih
    obtain_dep ⟨add,read⟩ := Classical.axiomOfChoice (fun t => KP.exists_insert K t a)
    refine ⟨Q ++ Q.map add,fun s => ⟨?_,?_⟩⟩
    · intro hs x xs
      rcases List.mem_append.mp hs with h | h
      · exact List.mem_cons_of_mem _ ((hQ s).mp h x xs)
      · obtain ⟨t,tQ,rfl⟩ := List.mem_map.mp h
        exact List.mem_cons.mpr (((read t x).mp xs).elim (fun xt => .inr ((hQ t).mp tQ x xt)) .inl)
    · intro hs
      by_cases as : M.mem a s
      · obtain_dep ⟨z,hz⟩ := KP.exists_pair K a a
        obtain_dep ⟨t,ht⟩ := KP.difference_exists_d K z s
        have mem x : M.mem x t ↔ M.mem x s ∧ x ≠ a :=
          (ht x).trans (and_congr_right fun _ => not_congr ((hz x).trans or_self_iff))
        have tQ := (hQ t).mpr (fun x xt => (List.mem_cons.mp (hs x ((mem x).mp xt).1)).resolve_left ((mem x).mp xt).2)
        have eq := K.1.eq_of_same_members (add t) s (fun x => (read t x).trans ⟨fun h =>
          h.elim (fun h => ((mem x).mp h).1) (fun e => e.symm ▸ as),fun h => by
          by_cases e : x = a
          · exact .inr e
          · exact .inl ((mem x).mpr ⟨h,e⟩)⟩)
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,tQ,eq⟩))
      · exact List.mem_append.mpr (.inl ((hQ s).mpr fun x xs =>
          (List.mem_cons.mp (hs x xs)).resolve_left (fun e => as (e ▸ xs))))

end YesMetaZFC.SetTheory
