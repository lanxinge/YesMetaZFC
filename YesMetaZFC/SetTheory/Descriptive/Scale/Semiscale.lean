import YesMetaZFC.SetTheory.Descriptive.Borel.SuslinCode
import YesMetaZFC.SetTheory.Descriptive.Coding.SequenceCons
open scoped YesMetaZFC.Tactic.Slim

/-! # 半尺度由比较关系给出

把各维的严格比较放在 ω × B 上。闭性用每个精度的一整行见证表述。
较高精度的任意两行在早期维度都不可严格比较时，极限属于相应一侧。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Ss_lt_d / ss_lt_m (P n y t) in M :=
  ⟪∃ a b, KPair_d(a,n,y) ∧ KPair_d(b,n,t) ∧ Rd_entry_d(a,b,P)⟫

variable (b : Bool) in
set_predicate Ss_side_d / ss_side_m (X y) in M :=
  ⟪if b then y ∈ X else y ∉ X⟫

variable (b : Bool) in
set_predicate Ss_sample_d / ss_sample_m (ω B X P x Q) in M :=
  ⟪(∀ i ∈ ω, ∃ y ∈ B, Rd_entry_d(i,y,Q)) ∧
    (∀ i ∈ ω, ∀ y ∈ B, Rd_entry_d(i,y,Q) → (if b then y ∈ X else y ∉ X) ∧ Alt_same_d(i,x,y)) ∧
    (∀ i ∈ ω, ∀ j ∈ ω, ∀ y ∈ B, ∀ t ∈ B, Rd_entry_d(i,y,Q) → Rd_entry_d(j,t,Q) →
      ∀ n ∈ i, n ∈ j → ¬ Ss_lt_d(P,n,y,t))⟫

structure Ss_scale_d (J : kpair_convention_l.Interpretation M) (b : Bool) (ω B X P : M.Domain) : Prop where
  wf : ∀ C, M.IsCartesianProduct J C ω B → Wf_rel_d C P
  closed : ∀ x, M.mem x B → ∀ Q, Ss_sample_d b ω B X P x Q → if b then M.mem x X else ¬ M.mem x X

set_predicate Ss_path_d / ss_path_m (ω β g x v) in M :=
  ⟪Fn0_d(ω,β,v) ∧ ∀ n i, Rd_entry_d(n,i,v) → Ks_value_d(g,n,x,i)⟫

variable {ω B C X β P g : M.Domain} {b : Bool}
  (base : Baire_d I ω B) (prod : M.IsCartesianProduct I C ω B)
  (fn : M.IsSetFunctionFromTo I g C β)

include base in
theoremₛ cons_real_injective_l {e n m x y w} (he : ∀ v, ¬ M.mem v e)
    (hx : M.mem x B) (hy : M.mem y B) (hw : M.mem w B)
    (u : Cons_d I e n x w) (v : Cons_d I e m y w) : n = m ∧ x = y := by
  have fx := (base.2 x).mp hx
  have fy := (base.2 y).mp hy
  have fw := (base.2 w).mp hw
  refine ⟨fw.1.2 e n m ((u.2 e n).mpr (Or.inl ⟨rfl,rfl⟩)) ((v.2 e m).mpr (Or.inl ⟨rfl,rfl⟩)),?_⟩
  apply (fn0_of_function_l k fx).ext_l Z.1 (fn0_of_function_l k fy)
  intro i hi
  obtain ⟨a,_,ia⟩ := fx.2.2 i hi
  obtain ⟨j,sj,_⟩ := base.1.1.2 i hi
  exact ⟨a,ia,(v.successor_l I Z base.1 he hi sj).mp ((u.successor_l I Z base.1 he hi sj).mpr ia)⟩

include base prod in
theoremₛ ss_rows_l : ∃ p, Ao_onto_d I B C p := by
  obtain ⟨e,he,_⟩ := base.1.1.1
  obtainₛ (point) p,fp,read := ⟪w ∈ B ↦ a ∈ C |
    ∃ n ∈ ω, ∃ x ∈ B, KPair_d(a,n,x) ∧ Cons_d(e,n,x,w)⟫ using I
  case value =>
    intro w hw
    obtain ⟨n,x,hn,fx,add⟩ := tail_omega_l I Z base.1 he ((base.2 w).mp hw)
    obtain ⟨a,nx⟩ := I.total n x
    have hx := (base.2 x).mpr fx
    refine ⟨a,(prod a).mpr ⟨n,hn,x,hx,nx⟩,⟨n,hn,x,hx,nx,add⟩,?_⟩
    rintro t ⟨m,_,y,hy,my,add'⟩
    obtain ⟨rfl,rfl⟩ := cons_real_injective_l Z base he hx hy hw add add'
    exact I.unique nx my
  refine ⟨p,fp,fun a ha => ?_⟩
  obtain ⟨n,hn,x,hx,nx⟩ := (prod a).mp ha
  obtain ⟨w,fw,add⟩ := cons_omega_l I Z base.1 he hn ((base.2 x).mp hx)
  have hw := (base.2 w).mpr fw
  exact ⟨w,hw,(read w a).mpr ⟨hw,n,hn,x,hx,nx,add⟩⟩

include prod fn in
theoremₛ ss_path_l {x} (hx : M.mem x B) : ∃ v, Ss_path_d ω β g x v := by
  obtainₛ (point) v,fv,read := ⟪n ∈ ω ↦ i ∈ β | Ks_value_d(g,n,x,i)⟫ using I
  case value =>
    intro n hn
    obtain ⟨a,nx⟩ := I.total n x
    obtain ⟨i,hi,ai⟩ := fn.2.2 a ((prod a).mpr ⟨n,hn,x,hx,nx⟩)
    refine ⟨i,hi,⟨a,nx,ai⟩,?_⟩
    rintro j ⟨b,my,bj⟩
    exact fn.1.2 a i j ai (I.unique my nx ▸ bj)
  exact ⟨v,fn0_of_function_l k fv,fun n i h => ((read n i).mp h).2⟩

include fn in
theoremₛ ss_rank_tie_l (rank : Wr_d I C P g) {x y v w n a}
    (u : Ss_path_d ω β g x v) (t : Ss_path_d ω β g y w)
    (nv : Rd_entry_d n a v) (nw : Rd_entry_d n a w) : ¬ Ss_lt_d P n x y := by
  obtain ⟨p,nx,pa⟩ := u.2 n a nv
  obtain ⟨q,ny,qa⟩ := t.2 n a nw
  rintro ⟨p',q',nx',ny',pq⟩
  obtain rfl := I.unique nx nx'
  obtain rfl := I.unique ny ny'
  exact KP.mem_irrefl_d k a (((rank.2.2 q a qa).2 a).mpr ⟨p,a,fn.input_mem_of_pairMember pa,pq,pa,Or.inl rfl⟩)

theoremₛ Ss_scale_d.suslin_l (space : Baire_d I ω B) (scale : Ss_scale_d I b ω B X P) :
    Os_small_d I b ω B X := by
  letₛ C := ⟪ω × B⟫ using I
  obtain ⟨β,g,ord,fn,onto,rank⟩ := wr_exists_l I Z (scale.wf C hC)
  obtain ⟨p,fp,surj⟩ := ss_rows_l Z space hC
  obtain ⟨r,fr,graph⟩ := ZF.exists_compositionFunction Z I fp fn
  have cover : Ao_onto_d I B β r := by
    refine ⟨fr,fun a ha => ?_⟩
    obtain ⟨t,ht,ta⟩ := onto a ha
    obtain ⟨x,hx,xt⟩ := surj t ht
    exact ⟨x,hx,(graph x a).mpr ⟨hx,t,xt,ta⟩⟩
  obtain ⟨κ,cap,size⟩ := ao_bound_l Z space ord cover
  letₛ A := ⟪B ∪ (ω ⟶ β as D)⟫ using I
  obtainₛ T,rel,read := ⟪y, v ∈ A | y ∈ B ∧ Ss_side_d[b] (X,y) ∧ Ss_path_d(ω,β,g,y,v)⟫ using I
  have entry y v : Rd_entry_d y v T ↔
      M.mem y B ∧ (if b then M.mem y X else ¬ M.mem y X) ∧ Ss_path_d ω β g y v :=
    (read y v).trans ⟨fun h => h.2.2,fun h => ⟨(hA y).mpr (Or.inl h.1),
      (hA v).mpr (Or.inr ((hD v).mpr (fn0_function_l k h.2.2.1))),h⟩⟩
  refine ⟨κ,β,T,cap,ord,size,fun y v yv => ⟨((entry y v).mp yv).1,((entry y v).mp yv).2.2.1⟩,
    fun x hx => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨z,path⟩ := ss_path_l Z hC fn hx
    exact ⟨z,path.1,fun _ _ => ⟨x,z,(entry x z).mpr ⟨hx,h,path⟩,
      (fun _ _ _ v => v),fun _ _ _ v => v⟩⟩
  · rintro ⟨z,fz,lim⟩
    letₛ A' := ⟪ω ∪ B⟫
    obtainₛ Q,rel',rows := ⟪i, y ∈ A' | ∃ v, Rd_entry_d(y,v,T) ∧ Alt_same_d(i,x,y) ∧ Alt_same_d(i,z,v)⟫ using I
    refine scale.closed x hx Q ⟨fun i hi => ?_,fun i _ y _ iy => ?_,?_⟩
    · obtain ⟨y,v,yv,xy,zv⟩ := lim i hi
      have hy := ((entry y v).mp yv).1
      exact ⟨y,hy,(rows i y).mpr ⟨(hA' i).mpr (Or.inl hi),(hA' y).mpr (Or.inr hy),v,yv,xy,zv⟩⟩
    · obtain ⟨_,_,v,yv,xy,_⟩ := (rows i y).mp iy
      exact ⟨((entry _ _).mp yv).2.1,xy⟩
    · intro i hi j _ y _ t _ iy jt n ni nj
      obtain ⟨_,_,v,yv,_,zv⟩ := (rows i y).mp iy
      obtain ⟨_,_,w,tw,_,zw⟩ := (rows j t).mp jt
      obtain ⟨a,_,na⟩ := fz.2.1 n (space.1.transitive k i hi n ni)
      exact ss_rank_tie_l Z fn rank ((entry _ _).mp yv).2.2 ((entry _ _).mp tw).2.2 (zv n ni a na) (zw n nj a na)

theoremₛ ss_plus_l {S V P' : M.Domain} (frame : Adp_base_d I ω S B V)
    (ad : AD_d I) (dc : Dc_d I ω) (sub : M.MemberSubset X B)
    (pos : Ss_scale_d I true ω B X P) (neg : Ss_scale_d I false ω B X P') :
    Adp_set_d I ω S B V X :=
  os_plus_l Z frame ad dc sub (pos.suslin_l Z frame.1) (neg.suslin_l Z frame.1)

end YesMetaZFC.SetTheory.Descriptive
