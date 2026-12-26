import YesMetaZFC.SetTheory.Descriptive.Partition.ResponseBound
open scoped YesMetaZFC.Tactic.Slim

/-! # 有规范共尾列的无界集

取单调膨胀映射的 ω 步极限。每个极限都对映射封闭，因而较小的
极限至多等于较大极限所用的初值。选用最小初值即可同时指定所有列。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)

set_predicate Kl_iter_d / kl_iter_m (ω δ m a f h) in M using J :=
  ⟪dc_chain_sat_l(ω,δ,m,a,f) ∧ (∀ x, x ∈ h ↔ ∃ n t, Rd_entry_d(n,t,f) ∧ x ∈ t)⟫

set_predicate Kl_start_d / kl_start_m (ω δ m a h) in M using J :=
  ⟪a ∈ δ ∧ ∃ f, Kl_iter_d(ω,δ,m,a,f,h)⟫

set_predicate Kl_block_d / kl_block_m (ω δ m h f) in M using J :=
  ⟪∃ a ∈ δ, Kl_iter_d(ω,δ,m,a,f,h) ∧ (∀ b ∈ a, ¬ Kl_start_d(ω,δ,m,b,h))⟫

set_predicate Kl_closed_d / kl_closed_m (m h) in M :=
  ⟪∀ x ∈ h, ∀ y, Rd_entry_d(x,y,m) → y ∈ h⟫

structure Kl_family_d (ω δ m H : M.Domain) : Prop where
  sub : M.MemberSubset H δ
  unbounded : ∀ a, M.mem a δ → ∃ h, M.mem h H ∧ M.mem a h
  block : ∀ h, M.mem h H → ∃ f, Kl_block_d J ω δ m h f

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω δ m a h f : M.Domain} (hw : M.IsOmega ω) (jump : Kp_jump_d I δ m)
  (iter : Kl_iter_d I ω δ m a f h)
include hw jump

theoremₛ kl_iter_l (cap : Kp_bound_d I ω δ) (ha : M.mem a δ) :
    ∃ h f, M.mem h δ ∧ M.mem a h ∧ Kl_iter_d I ω δ m a f h := by
  obtain ⟨f,fn,init,step⟩ := ZFC.iterate_l I Z hw jump.fn ha
  obtain ⟨j,hj,upper⟩ := cap.bound f fn
  letₛ A := ⟪h ∈ δ | ∀ n t, Rd_entry_d(n,t,f) → t ∈ h⟫
  obtain ⟨h,hh,min⟩ := KP.mem_minimal_exists_d k ⟨j,(hA j).mpr ⟨hj,upper⟩⟩
  obtain ⟨hd,lt⟩ := (hA h).mp hh
  obtain ⟨z,hz,_⟩ := hw.1.1
  refine ⟨h,f,hd,lt z a (init z hz),⟨fn,init,step⟩,fun x => ⟨?_,?_⟩⟩
  · intro xh
    apply Classical.byContradiction
    intro no
    refine min x ((hA x).mpr ⟨cap.ord.transitive _ hd _ xh,fun n t nt => ?_⟩) xh
    obtain ⟨l,succ,hl⟩ := hw.1.2 n ((fn.2.1 n).mpr ⟨t,nt⟩)
    obtain ⟨u,_,lu⟩ := fn.2.2 l hl
    have tu := jump.step (step n l t u succ nt lu)
    rcases (cap.ord.mem hd).compare_eq_l Z.1 xh (lt l u lu) with eq | xu | ux
    · exact eq.symm ▸ tu
    · exact (no ⟨l,u,lu,xu⟩).elim
    · exact ((cap.ord.mem hd).mem xh).transitive u ux t tu
  · rintro ⟨n,t,nt,xt⟩
    exact (cap.ord.mem hd).transitive _ (lt n t nt) _ xt

theoremₛ kl_family_l (cap : Kp_bound_d I ω δ) : ∃ H, Kl_family_d I ω δ m H := by
  letₛ H := ⟪h ∈ δ | ∃ a, Kl_start_d(ω,δ,m,a,h)⟫ using I
  refine ⟨H,fun h hh => ((hH h).mp hh).1,fun a ha => ?_,fun h hh => ?_⟩
  · obtain ⟨h,f,hd,ah,it⟩ := kl_iter_l Z hw jump cap ha
    exact ⟨h,(hH h).mpr ⟨hd,a,ha,f,it⟩,ah⟩
  · obtain ⟨_,a,ha,got⟩ := (hH h).mp hh
    letₛ A := ⟪b ∈ δ | Kl_start_d(ω,δ,m,b,h)⟫ using I
    obtain ⟨b,hb,min⟩ := KP.mem_minimal_exists_d k ⟨a,(hA a).mpr ⟨ha,ha,got⟩⟩
    obtain ⟨bd,_,f,it⟩ := (hA b).mp hb
    exact ⟨f,b,bd,it,fun c cb hc => min c ((hA c).mpr ⟨hc.1,hc⟩) cb⟩

include iter

theoremₛ Kl_iter_d.unique_l {g} (other : Kl_iter_d I ω δ m a g h) : f = g := by
  have same : ∀ n, M.mem n ω → ∀ t, Rd_entry_d n t f → Rd_entry_d n t g := by
    apply hw.induction (fun n => ∀ t, Rd_entry_d n t f → Rd_entry_d n t g)
    · letₛ A := ⟪n ∈ ω | ∀ t, Rd_entry_d(n,t,f) → Rd_entry_d(n,t,g)⟫
      exact ⟨A,hA⟩
    · intro z hz t zt
      exact iter.1.1.1.2 z a t (iter.1.2.1 z hz) zt ▸ other.1.2.1 z hz
    · intro n hn ih l succ t lt
      obtain ⟨s,_,ns⟩ := iter.1.1.2.2 n hn
      obtain ⟨u,_,lu⟩ := other.1.1.2.2 l ((iter.1.1.2.1 l).mpr ⟨t,lt⟩)
      have eq := jump.fn.1.2 s u t (other.1.2.2 n l s u succ (ih s ns) lu)
        (iter.1.2.2 n l s t succ ns lt)
      exact eq ▸ lu
  apply (fn0_of_function_l k iter.1.1).ext_l Z.1 (fn0_of_function_l k other.1.1)
  intro n hn
  obtain ⟨t,_,nt⟩ := iter.1.1.2.2 n hn
  exact ⟨t,nt,same n hn t nt⟩

theoremₛ Kl_iter_d.lt_l {n t} (nt : Rd_entry_d n t f) : M.mem t h := by
  obtain ⟨l,succ,hl⟩ := hw.1.2 n ((iter.1.1.2.1 n).mpr ⟨t,nt⟩)
  obtain ⟨u,_,lu⟩ := iter.1.1.2.2 l hl
  exact (iter.2 t).mpr ⟨l,u,lu,jump.step (iter.1.2.2 n l t u succ nt lu)⟩

theoremₛ Kl_iter_d.closed_l (hd : M.mem h δ) : Kl_closed_d m h := by
  intro x xh y xy
  obtain ⟨n,t,nt,xt⟩ := (iter.2 x).mp xh
  obtain ⟨l,succ,hl⟩ := hw.1.2 n ((iter.1.1.2.1 n).mpr ⟨t,nt⟩)
  obtain ⟨u,_,lu⟩ := iter.1.1.2.2 l hl
  have uh := iter.lt_l Z hw jump lu
  exact (jump.mono xy (iter.1.2.2 n l t u succ nt lu) xt).elim
    (fun eq => eq.symm ▸ uh) ((jump.ord.mem hd).transitive _ uh _)

theoremₛ Kl_iter_d.below_l {b} (bd : M.mem b δ) (closed : Kl_closed_d m b)
    (ab : M.mem a b) : M.MemberSubset h b := by
  have low : ∀ n, M.mem n ω → ∀ t, Rd_entry_d n t f → M.mem t b := by
    apply hw.induction (fun n => ∀ t, Rd_entry_d n t f → M.mem t b)
    · letₛ A := ⟪n ∈ ω | ∀ t, Rd_entry_d(n,t,f) → t ∈ b⟫
      exact ⟨A,hA⟩
    · intro z hz t zt
      exact iter.1.1.1.2 z a t (iter.1.2.1 z hz) zt ▸ ab
    · intro n hn ih l succ t lt
      obtain ⟨s,_,ns⟩ := iter.1.1.2.2 n hn
      exact closed s (ih s ns) t (iter.1.2.2 n l s t succ ns lt)
  intro x xh
  obtain ⟨n,t,nt,xt⟩ := (iter.2 x).mp xh
  exact (jump.ord.mem bd).transitive _ (low n ((iter.1.1.2.1 n).mpr ⟨t,nt⟩) _ nt) _ xt

/-- 同时包含初值和各真前驱的上界判断。 -/
theoremₛ Kl_iter_d.prefix_l {n t} (nt : Rd_entry_d n t f) :
    (a = t ∨ M.mem a t) ∧ ∀ i, M.mem i n → ∀ y, Rd_entry_d i y f → M.mem y t := by
  have seq := iter.1.1
  suffices all : ∀ n, M.mem n ω → ∀ t, Rd_entry_d n t f →
      (a = t ∨ M.mem a t) ∧ ∀ i, M.mem i n → ∀ y, Rd_entry_d i y f → M.mem y t from
    all n ((seq.2.1 n).mpr ⟨t,nt⟩) t nt
  apply hw.induction (fun n => ∀ t, Rd_entry_d n t f →
    (a = t ∨ M.mem a t) ∧ ∀ i, M.mem i n → ∀ y, Rd_entry_d i y f → M.mem y t)
  · letₛ A := ⟪n ∈ ω | ∀ t, Rd_entry_d(n,t,f) →
      (a = t ∨ a ∈ t) ∧ ∀ i ∈ n, ∀ y, Rd_entry_d(i,y,f) → y ∈ t⟫
    exact ⟨A,hA⟩
  · intro z hz u zu
    exact ⟨Or.inl (seq.1.2 z a u (iter.1.2.1 z hz) zu),fun i hi => (hz i hi).elim⟩
  · intro i hi ih l succ u lu
    obtain ⟨s,_,is'⟩ := seq.2.2 i hi
    have su := jump.step (iter.1.2.2 i l s u succ is' lu)
    have sub := (jump.ord.mem (seq.output_mem_of_pairMember lu)).transitive _ su
    obtain ⟨le,low⟩ := ih s is'
    refine ⟨Or.inr (le.elim (fun eq => eq.symm ▸ su) (sub a)),fun j jl y jy => ?_⟩
    rcases (succ j).mp jl with ji | eq
    · exact sub y (low j ji y jy)
    · exact seq.1.2 i s y is' (Z.1.eq_of_same_members j i eq ▸ jy) ▸ su

omit iter in
theoremₛ Kl_block_d.unique_l {g} (left : Kl_block_d I ω δ m h f) (right : Kl_block_d I ω δ m h g) : f = g := by
  obtain ⟨a,ha,u,min⟩ := left
  obtain ⟨b,hb,v,least⟩ := right
  rcases jump.ord.compare_eq_l Z.1 ha hb with rfl | ab | ba
  · exact u.unique_l Z hw jump v
  · exact (least a ab ⟨ha,f,u⟩).elim
  · exact (min b ba ⟨hb,g,v⟩).elim

theoremₛ Kl_iter_d.separate_l {b g n t} (bd : M.mem b δ) (bh : M.mem b h)
    (block : Kl_block_d I ω δ m b g) (nt : Rd_entry_d n t f) : M.MemberSubset b t := by
  obtain ⟨_,_,prev,_⟩ := block
  have low : ¬ M.mem a b := fun ab =>
    KP.mem_irrefl_d k b (iter.below_l Z hw jump bd (prev.closed_l Z hw jump bd) ab b bh)
  have sub : M.MemberSubset b a := by
    obtain ⟨e,he,_⟩ := hw.1.1
    have ha := iter.1.1.output_mem_of_pairMember (iter.1.2.1 e he)
    rcases jump.ord.compare_eq_l Z.1 bd ha with rfl | ba | ab
    · exact fun _ h => h
    · exact (jump.ord.mem ha).transitive _ ba
    · exact (low ab).elim
  rcases (iter.prefix_l Z hw jump nt).1 with rfl | at'
  · exact sub
  · exact fun y hy => (jump.ord.mem (iter.1.1.output_mem_of_pairMember nt)).transitive _ at' y (sub y hy)

end YesMetaZFC.SetTheory.Descriptive
