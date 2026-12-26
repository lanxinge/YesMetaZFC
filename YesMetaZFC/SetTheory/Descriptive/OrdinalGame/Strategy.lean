import YesMetaZFC.SetTheory.Descriptive.OrdinalGame.Parallel
open scoped YesMetaZFC.Tactic.Slim

/-! # 消去辅助标号，得到原博弈中的策略

在齐次集内找任一可用标号。用它能够强迫下降的原着法，
对该局面上的每一份齐次标号都有效。因此只需选择原着法的最小值。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Oa_entry_d / oa_entry_m (ω S C Y H R δ α G p a) in M using J :=
  ⟪a ∈ C ∧ ∃ s ∈ S, ∃ l, KPair_d(p,s,l) ∧ Oa_mark_d(Y,H,R,δ,s,l) ∧ Oa_move_d(ω,S,Y,H,R,δ,α,G,s,l,a)⟫

set_predicate Oa_use_d / oa_use_m (Y H R A Q s a) in M :=
  ⟪∃ l, Oa_mark_d(Y,H,R,A,s,l) ∧ Ko_answer_d(Q,s,l,a)⟫

set_predicate Oa_free_d / oa_free_m (C Y H R A Q s a) in M :=
  ⟪Oa_use_d(Y,H,R,A,Q,s,a) ∨ ¬ (∃ c ∈ C, Oa_use_d(Y,H,R,A,Q,s,c))⟫

variable {ω C S V Y H R δ α G U : M.Domain} {b : Bool}

theoremₛ oa_table_l (ω S C Y H R δ α G : M.Domain) :
    ∃ Q, ∀ s l a, M.mem s S → Oa_mark_d Y H R δ s l → M.mem a C →
      (Ko_answer_d Q s l a ↔ Oa_move_d I ω S Y H R δ α G s l a) := by
  letₛ T := ⟪S × (𝒫((Y × δ as W)) as L)⟫ using I
  letₛ J := ⟪T ∪ C⟫
  obtainₛ Q,rel,read := ⟪p, a ∈ J | Oa_entry_d(ω,S,C,Y,H,R,δ,α,G,p,a)⟫ using I
  refine ⟨Q,fun s l a hs mark ha => ⟨?_,?_⟩⟩
  · rintro ⟨p,pair,pa⟩
    obtain ⟨_,_,_,s',_,l',pair',_,move⟩ := (read p a).mp pa
    obtain ⟨rfl,rfl⟩ := I.injective pair pair'
    exact move
  · intro move
    obtain ⟨p,pair⟩ := I.total s l
    have pt := (hT p).mpr ⟨s,hs,l,(hL l).mpr (mark.sub_l Z hW),pair⟩
    exact ⟨p,pair,(read p a).mpr ⟨(hJ p).mpr (Or.inl pt),(hJ a).mpr (Or.inr ha),ha,s,hs,l,pair,mark,move⟩⟩

include Z in
theoremₛ oa_least_l (ord : M.IsOrdinal C) (ne : ∃ a, M.mem a C) (S Y H R A Q : M.Domain) :
    ∃ σ, Fn0_d S C σ ∧ ∀ s a, Rd_entry_d s a σ → Oa_free_d C Y H R A Q s a := by
  obtainₛ (point) σ,fn,read := ⟪s ∈ S ↦ a ∈ C | a ∈ C ∧ Oa_free_d(C,Y,H,R,A,Q,s,a) ∧
    (∀ t ∈ a, ¬ Oa_free_d(C,Y,H,R,A,Q,s,t))⟫ using I
  case total =>
    intro s _
    letₛ E := ⟪a ∈ C | Oa_free_d(C,Y,H,R,A,Q,s,a)⟫
    have ex : ∃ a, M.mem a E := by
      by_cases h : ∃ a, M.mem a C ∧ Oa_use_d Y H R A Q s a
      · obtain ⟨a,ha,act⟩ := h
        exact ⟨a,(hE a).mpr ⟨ha,Or.inl act⟩⟩
      · exact ne.elim fun a ha => ⟨a,(hE a).mpr ⟨ha,Or.inr h⟩⟩
    obtain ⟨a,ha,min⟩ := KP.mem_minimal_exists_d k ex
    obtain ⟨ac,free⟩ := (hE a).mp ha
    exact ⟨a,ac,free,fun t ta h => min t ((hE t).mpr ⟨ord.transitive _ ac _ ta,h⟩) ta⟩
  case unique =>
    rintro s _ a t ⟨ac,act,min⟩ ⟨tc,use,least⟩
    rcases ord.compare_eq_l Z.1 ac tc with eq | at' | ta
    · exact eq
    · exact (least a at' act).elim
    · exact (min t ta use).elim
  exact ⟨σ,fn0_of_function_l k fn,fun s a sa => ((read s a).mp sa).2.2.1⟩

variable (reg : Oa_region_d I b ω C S V Y H R δ α G U)
include reg

theoremₛ Oa_region_d.strategy_l (ord : M.IsOrdinal C) (ne : ∃ a, M.mem a C)
    (table : Ko_table_d S C Y H R δ) :
    ∃ A σ, M.MemberSubset A δ ∧ Oc_unbounded_d δ A ∧ Fn0_d S C σ ∧
      ∀ s l i a, Oa_level_d α G s l i → Oa_turn_d I b V s → Oa_mark_d Y H R A s l →
        Rd_entry_d s a σ → Oa_move_d I ω S Y H R δ α G s l a := by
  obtain ⟨Q,read⟩ := oa_table_l Z ω S C Y H R δ α G
  obtain ⟨A,sub,un,same⟩ := table Q
  obtain ⟨σ,fn,choose⟩ := oa_least_l Z ord ne S Y H R A Q
  refine ⟨A,σ,sub,un,fn,?_⟩
  intro s l i a level turn mark sa
  obtain ⟨hs,ha⟩ := fn.bound_l sa
  obtain ⟨W,low,force⟩ := reg.lower s l i level
  obtain ⟨c,hc,pass⟩ := force.1 turn
  have avail : Oa_use_d Y H R A Q s c :=
    ⟨l,mark,(read _ _ _ hs (mark.weaken_l sub) hc).mpr ⟨i,W,level,low,pass⟩⟩
  obtain ⟨r,⟨X,slice,label⟩,qr⟩ := (choose s a sa).resolve_right fun h => h ⟨c,hc,avail⟩
  apply (read _ _ _ hs (mark.weaken_l sub) ha).mp
  obtain ⟨X',slice',label'⟩ := mark
  obtain rfl := slice.unique_l Z.1 slice'
  exact (same s X hs slice r l label label' a ha).mp qr

set_predicate Oa_copy_d / oa_copy_m (Y H R A s L l) in M :=
  ⟪Oa_mark_d(Y,H,R,A,s,l) ∧ l ⊆ L⟫

set_predicate Oa_play_d / oa_play_m (S Y H R A x L α G i) in M :=
  ⟪∃ s ∈ S, ∃ l, s ⊆ x ∧ Oa_copy_d(Y,H,R,A,s,L,l) ∧ Oa_level_d(α,G,s,l,i)⟫

omit reg in
include Z in
theoremₛ oa_copy_l {A x X L s} (fiber : Oa_fiber_d S Y H x X) (label : Ko_label_d X R A L)
    (hs : M.mem s S) (sx : M.MemberSubset s x) : ∃ l, Oa_copy_d Y H R A s L l := by
  obtain ⟨T,slice⟩ := ks_slice_l Z Y H s
  letₛ l := ⟪L ↾ T⟫ using I
  have fn := hl.isSetFunctionFromTo (fn0_function_l k label.1) (fiber.slice_l hs sx slice)
  have sub := (ds_restrict_iff_l I fn (fn0_function_l k label.1).1).mp hl
  exact ⟨l,⟨T,slice,fn0_of_function_l k fn,fun y t a b ya tb =>
    label.2 _ _ _ _ ((hl.2 _ _).mp ya).2 ((hl.2 _ _).mp tb).2⟩,sub⟩

omit reg in
include Z in
theoremₛ Oa_copy_d.mono_l {s t X A L l r} (sys : Oa_system_d S Y H R)
    (label : Ko_label_d X R A L)
    (hs : M.mem s S) (ht : M.mem t S) (st : M.MemberSubset s t)
    (left : Oa_copy_d Y H R A s L l) (right : Oa_copy_d Y H R A t L r) :
    M.MemberSubset l r := by
  obtain ⟨⟨P,hp,fl⟩,sl⟩ := left
  obtain ⟨⟨Q,hq,fr⟩,sr⟩ := right
  have inc y (hy : M.mem y P) : M.mem y Q := by
    obtain ⟨yy,sy⟩ := (hp y).mp hy
    exact (hq y).mpr ⟨yy,sys.mono s t y hs ht st yy sy⟩
  have fn := (fn0_function_l k label.1).1
  exact ds_prefix_mono_l I (fn0_function_l k fl.1) (fn0_function_l k fr.1).1
    ((ds_restrict_iff_l I (fn0_function_l k fl.1) fn).mpr sl)
    ((ds_restrict_iff_l I (fn0_function_l k fr.1) fn).mpr sr) inc

theoremₛ Oa_region_d.win_l {κ D W e} (hw : M.IsOmega ω) (space : Fseq_space_d I ω C S)
    (runs : M.IsFunctionSpace I D ω C) (ord : M.IsOrdinal C) (ne : ∃ a, M.mem a C)
    (ok : M.IsOrdinal κ) (size : M.CardinalLessOrEqual I Y κ)
    (short : Kp_bound_d I κ δ) (table : Ko_table_d S C Y H R δ)
    (rep : Oa_rep_d b S Y H R D W) (empty : ∀ y, ¬ M.mem y e) (root : Rd_entry_d e e U) :
    ∃ σ, Cg_win_d I b ω C S V D W σ := by
  obtain ⟨A,σ,sub,un,fn,policy⟩ := reg.strategy_l Z ord ne table
  refine ⟨σ,fn,fun x hx follow => ?_⟩
  obtain ⟨X,fiber⟩ := oa_fiber_l Z S Y H x
  apply (rep.2 x X hx fiber).mpr
  intro wf
  have xy : M.CardinalLessOrEqual I X Y := ZF.exists_inclusionInjection Z I fiber.sub_l
  obtain ⟨L,label⟩ := ko_full_l Z short sub un ok (xy.comp_l Z size) wf
  letₛ E := ⟪i ∈ α | Oa_play_d(S,Y,H,R,A,x,L,α,G,i)⟫
  obtain ⟨j,hj⟩ := reg.level _ _ root
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain rfl := Z.1.eq_of_same_members e z fun y => iff_of_false (empty y) (hz y)
  have es := (space e).mpr ⟨e,zw,ds_empty_fun_l I empty⟩
  have esub (a : M.Domain) : M.MemberSubset e a := fun y h => (empty y h).elim
  obtain ⟨i,hi,min⟩ := KP.mem_minimal_exists_d k ⟨j,(hE j).mpr
    ⟨hj.1,e,es,e,esub x,⟨rep.1.root_l empty,esub L⟩,hj⟩⟩
  obtain ⟨_,s,hs,l,sx,copy,level⟩ := (hE i).mp hi
  obtain ⟨n,hn,fs⟩ := (space s).mp hs
  obtain ⟨a,ha,na⟩ := ((runs x).mp hx).2.2 n hn
  obtain ⟨m,t,hm,ft,end'⟩ := ZF.fseq_end_exists_l I Z hw hn fs ha
  have ht := (space t).mpr ⟨m,hm,ft⟩
  have tx := ds_append_sub_l I Z.1 fs end' sx na
  obtain ⟨r,next⟩ := oa_copy_l Z fiber label ht tx
  have st : M.MemberSubset s t := by
    obtain ⟨_,_,h⟩ := id end'
    have eq := h.prefix_sequence.2.2.2.eq Z.1 fs.2.1
    exact (ds_restrict_iff_l I fs ft.1).mp (eq ▸ h.prefix_restriction)
  have kept := copy.mono_l Z rep.1 label hs ht st next
  have chosen (turn : Oa_turn_d I b V s) : Oa_move_d I ω S Y H R δ α G s l a :=
    policy _ _ _ _ level turn copy.1 (follow n hn ((Oa_turn_d.iff_l Z fs.2.1).mp turn) s
      ((ds_restrict_iff_l I fs ((runs x).mp hx).1).mpr sx) a na)
  obtain ⟨b',bi,below⟩ := reg.descend_l Z level ha chosen ht end' (next.1.weaken_l sub) kept
  exact min b' ((hE b').mpr ⟨below.1,t,ht,r,tx,next,below⟩) bi

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两边的标号序数可独立选取。对局完全在同一个 ZF + AD + DC 模型中进行。 -/
theoremₛ oa_det_l {ω C S V D W B κ Y H R Y' H' R'} (cap : Ao_bound_d I ω B κ)
    (ad : AD_d I) (dc : Dc_d I ω) (ord : M.IsOrdinal C) (ne : ∃ a, M.mem a C)
    (space : Fseq_space_d I ω C S) (runs : M.IsFunctionSpace I D ω C)
    (size : M.CardinalLessOrEqual I C κ)
    (sy : M.CardinalLessOrEqual I Y κ) (sy' : M.CardinalLessOrEqual I Y' κ)
    (pos : Oa_rep_d true S Y H R D W) (neg : Oa_rep_d false S Y' H' R' D W) :
    Cg_det_d I ω C S V D W := by
  have hw := cap.base.1
  have ss := cap.finite_l Z size space
  obtain ⟨δ,short,table⟩ := ko_space_l Z cap ss size sy pos.1.total ad H
  obtain ⟨δ',short',table'⟩ := ko_space_l Z cap ss size sy' neg.1.total ad H'
  obtain ⟨_,_,_,left⟩ := oa_region_l Z true ω C S V Y H R δ
  obtain ⟨_,_,_,right⟩ := oa_region_l Z false ω C S V Y' H' R' δ'
  obtain ⟨e,empty,_⟩ := hw.1.1
  rcases oa_root_l Z space left right hw dc empty runs pos neg with root | root
  · exact Or.inl (left.win_l Z hw space runs ord ne cap.card.1.1 sy short table pos empty root)
  · exact Or.inr (right.win_l Z hw space runs ord ne cap.card.1.1 sy' short' table' neg empty root)

end YesMetaZFC.SetTheory.Descriptive
