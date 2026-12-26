import YesMetaZFC.SetTheory.Descriptive.OrdinalGame.Region
import YesMetaZFC.SetTheory.FunctionCoordinates
open scoped YesMetaZFC.Tactic.Slim

/-! # 从相容标号列读出良基性 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Oa_fiber_d / oa_fiber_m (S Y H x X) in M :=
  ⟪∀ y, y ∈ X ↔ y ∈ Y ∧ ∃ s ∈ S, s ⊆ x ∧ Rd_entry_d(s,y,H)⟫

structure Oa_system_d (S Y H R : M.Domain) : Prop where
  total : Ko_total_d Y R
  empty : ∀ e, (∀ y, ¬ M.mem y e) → ∀ t, M.mem t Y → ¬ Rd_entry_d e t H
  mono : ∀ s t y, M.mem s S → M.mem t S → M.MemberSubset s t → M.mem y Y →
    Rd_entry_d s y H → Rd_entry_d t y H

noncomputable defₛ Oa_rep_d (b : Bool) (S Y H R D W : M.Domain) : Prop :=
  Oa_system_d S Y H R ∧ ∀ x X, M.mem x D → Oa_fiber_d S Y H x X →
    ((if b then M.mem x W else ¬ M.mem x W) ↔ ¬ Wf_rel_d X R)

variable {ω C S Y H R δ D W x X : M.Domain} {b : Bool}

include Z in
theoremₛ oa_fiber_l (S Y H x : M.Domain) : ∃ X, Oa_fiber_d S Y H x X := by
  letₛ X := ⟪y ∈ Y | ∃ s ∈ S, s ⊆ x ∧ Rd_entry_d(s,y,H)⟫
  exact ⟨X,hX⟩

theoremₛ Oa_fiber_d.sub_l (h : Oa_fiber_d S Y H x X) : M.MemberSubset X Y :=
  fun y hy => ((h y).mp hy).1

theoremₛ Oa_fiber_d.slice_l {s L} (h : Oa_fiber_d S Y H x X) (hs : M.mem s S)
    (sx : M.MemberSubset s x) (slice : Ks_slice_d Y H s L) : M.MemberSubset L X := by
  intro y hy
  obtain ⟨hy,hit⟩ := (slice y).mp hy
  exact (h y).mpr ⟨hy,s,hs,sx,hit⟩

theoremₛ Oa_system_d.root_l {e} (sys : Oa_system_d S Y H R) (empty : ∀ x, ¬ M.mem x e) :
    Oa_mark_d Y H R δ e e := by
  have no {i a} (ia : Rd_entry_d i a e) : False := ia.elim fun p hp => empty p hp.2
  exact ⟨e,fun y => iff_of_false (empty y) (fun h => sys.empty e empty y h.1 h.2),
    ⟨fun p hp => (empty p hp).elim,fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩,
    fun _ _ _ _ ia => (no ia).elim⟩

theoremₛ oa_read_l {F G L} (hw : M.IsOmega ω) (space : Fseq_space_d I ω C S)
    (ff : M.IsSetFunctionFromTo I F ω S) (fg : M.IsSetFunctionFromTo I G ω L)
    (fx : M.IsSetFunctionFromTo I x ω C)
    (path : ∀ i s, Rd_entry_d i s F → M.IsSetFunctionFromTo I s i C ∧ M.MemberSubset s x)
    (fiber : Oa_fiber_d S Y H x X)
    (labels : ∀ i s l, Rd_entry_d i s F → Rd_entry_d i l G → Oa_mark_d Y H R δ s l)
    (next : ∀ i j l r, M.SuccessorOf j i → Rd_entry_d i l G → Rd_entry_d j r G → M.MemberSubset l r) :
    Wf_rel_d X R := by
  have inc := ZF.cc_increasing_of_successor_l I Z hw fg next
  have cover y (hy : M.mem y X) : ∃ i l a, Rd_entry_d i l G ∧ Rd_entry_d y a l ∧ M.mem a δ := by
    obtain ⟨yy,s,hs,sx,sy⟩ := (fiber y).mp hy
    obtain ⟨i,hi,fs⟩ := (space s).mp hs
    obtain ⟨t,_,it⟩ := ff.2.2 _ hi
    obtain ⟨ft,tx⟩ := path i t it
    obtain rfl := ((ds_restrict_iff_l I fs fx.1).mpr sx).eq Z.1 ((ds_restrict_iff_l I ft fx.1).mpr tx)
    obtain ⟨l,_,il⟩ := fg.2.2 _ hi
    obtain ⟨U,sl,mark⟩ := labels i s l it il
    obtain ⟨a,ha,ya⟩ := mark.1.2.1 y ((sl y).mpr ⟨yy,sy⟩)
    exact ⟨i,l,a,il,ya,ha⟩
  rintro T sub ⟨y,hy⟩
  letₛ A := ⟪a ∈ δ | ∃ t ∈ T, ∃ i l, Rd_entry_d(i,l,G) ∧ Rd_entry_d(t,a,l)⟫
  obtain ⟨i,l,a,il,ya,ha⟩ := cover y (sub _ hy)
  obtain ⟨u,hu,min⟩ := KP.mem_minimal_exists_d k ⟨a,(hA a).mpr ⟨ha,y,hy,i,l,il,ya⟩⟩
  obtain ⟨_,t,ht,j,r,jr,tu⟩ := (hA u).mp hu
  refine ⟨t,ht,?_⟩
  intro v hv vt
  obtain ⟨m,w,b,mw,vb,hb⟩ := cover v (sub _ hv)
  apply min b ((hA b).mpr ⟨hb,v,hv,m,w,mw,vb⟩)
  have read n g (ng : Rd_entry_d n g G) (rg : M.MemberSubset r g) (wg : M.MemberSubset w g) : M.mem b u := by
    obtain ⟨s,_,ns⟩ := ff.2.2 n (fg.input_mem_of_pairMember ng)
    obtain ⟨_,_,h⟩ := labels n s g ns ng
    exact h.2 v t b u (vb.elim fun p hp => ⟨p,hp.1,wg _ hp.2⟩) (tu.elim fun p hp => ⟨p,hp.1,rg _ hp.2⟩) vt
  rcases (hw.isOrdinal k).compare_eq_l Z.1 (fg.input_mem_of_pairMember jr) (fg.input_mem_of_pairMember mw)
      with eq | jm | mj
  · subst m
    obtain rfl := fg.1.2 j r w jr mw
    exact read j r jr (fun _ h => h) (fun _ h => h)
  · exact read m w mw (inc j m r w jm jr mw) (fun _ h => h)
  · exact read j r jr (fun _ h => h) (inc m j w r mj mw jr)

end YesMetaZFC.SetTheory.Descriptive
