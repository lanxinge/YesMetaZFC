import YesMetaZFC.SetTheory.Descriptive.Scale.Semiscale
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection
open scoped YesMetaZFC.Tactic.Slim

/-! # 序数树左端分支的有限前缀

每次只在同一长度、可以延长成整枝的串中取字典序最小者。
截短保持最小性，不需要预先在全部截面上选择分支。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Sm_word_d / sm_word_m (ω θ Y F T n x t) in M :=
  ⟪Fn0_d(n,θ,t) ∧ ∃ v q, Fn0_d(ω,θ,v) ∧ Fn0_d(ω,Y,q) ∧ Td_zip_d(x,v,q) ∧ Branch_d(F,T,q) ∧ t ⊆ v⟫

set_predicate Sm_first_d / sm_first_m (ω θ Y F T n x t) in M :=
  ⟪Sm_word_d(ω,θ,Y,F,T,n,x,t) ∧ (∀ u, Sm_word_d(ω,θ,Y,F,T,n,x,u) → ¬ Ok_lt_d(u,t))⟫

set_predicate Sm_less_d / sm_less_m (ω θ Y F T n x y) in M :=
  ⟪∃ s t, Sm_first_d(ω,θ,Y,F,T,n,x,s) ∧ Sm_first_d(ω,θ,Y,F,T,n,y,t) ∧ Ok_lt_d(s,t)⟫

set_predicate Sm_table_d / sm_table_m (ω θ Y F T B P) in M :=
  ⟪∀ a b, Rd_entry_d(a,b,P) ↔ ∃ n ∈ ω, ∃ x ∈ B, ∃ y ∈ B,
    KPair_d(a,n,x) ∧ KPair_d(b,n,y) ∧ Sm_less_d(ω,θ,Y,F,T,n,x,y)⟫

variable {ω θ Y F T H n m x y s t : M.Domain}
  (hw : M.IsOmega ω) (ord : M.IsOrdinal θ) (words : Fseq_space_d I ω θ H)
  (dc : Dc_d I ω)
include Z

include hw words dc in
theoremₛ sm_least_l {A} (hn : M.mem n ω) (same : ∀ t, M.mem t A → Fn0_d n θ t)
    (ne : ∃ t, M.mem t A) :
    ∃ t, M.mem t A ∧ ∀ u, M.mem u A → ¬ Ok_lt_d u t := by
  apply Classical.byContradiction
  intro no
  have sub : M.MemberSubset A H := fun t ht => (words t).mpr ⟨n,hn,fn0_function_l k (same t ht)⟩
  have down t (ht : M.mem t A) : ∃ u, M.mem u A ∧ Ok_lt_d u t :=
    Classical.byContradiction fun h => no ⟨t,ht,fun u hu lt => h ⟨u,hu,lt⟩⟩
  obtain ⟨_,_,path⟩ := ok_path_l Z hw words sub down dc ne
  obtain ⟨l,succ,hl⟩ := hw.1.2 _ hn
  obtain ⟨u,fu,_,v,hv,uv⟩ := path _ hl
  obtain ⟨a,_,na⟩ := fu.2.2 n succ.predecessor_mem
  have edge : Rd_entry_d n a v := na.elim fun p hp => ⟨p,hp.1,uv _ hp.2⟩
  exact KP.mem_irrefl_d k n ((same _ hv).bound_l edge).1

include hw words dc in
theoremₛ sm_first_l (pair : M.IsCartesianProduct I Y ω θ) (fx : Fn0_d ω ω x)
    (proj : Tp_projection_d I ω ω Y F T x) (hn : M.mem n ω) :
    ∃ t, Sm_first_d ω θ Y F T n x t := by
  letₛ A := ⟪t ∈ H | Sm_word_d(ω,θ,Y,F,T,n,x,t)⟫
  have read t : M.mem t A ↔ Sm_word_d ω θ Y F T n x t :=
    (hA t).trans ⟨And.right,fun h => ⟨(words t).mpr ⟨n,hn,fn0_function_l k h.1⟩,h⟩⟩
  obtain ⟨v,q,fv,fq,zip,branch⟩ := (tp_zip_branch_l Z pair fx).mp proj
  have fn := fn0_function_l k fv
  obtain ⟨s,fs,cut,_⟩ := ds_prefix_l I Z hw fn hn
  have sa := (read s).mpr ⟨fn0_of_function_l k fs,v,q,fv,fq,zip,branch,(ds_restrict_iff_l I fs fn.1).mp cut⟩
  obtain ⟨t,ht,min⟩ := sm_least_l Z hw words dc hn (fun u hu => ((read u).mp hu).1) ⟨s,sa⟩
  exact ⟨t,(read t).mp ht,fun u hu => min u ((read u).mpr hu)⟩

include hw ord in
theoremₛ Sm_first_d.compare_l (hn : M.mem n ω)
    (u : Sm_first_d ω θ Y F T n x s) (v : Sm_first_d ω θ Y F T n y t) :
    s = t ∨ Sm_less_d ω θ Y F T n x y ∨ Sm_less_d ω θ Y F T n y x := by
  by_cases st : M.MemberSubset s t
  · have fs := fn0_function_l k u.1.1
    have ft := fn0_function_l k v.1.1
    exact Or.inl (((ds_restrict_iff_l I fs ft.1).mpr st).eq Z.1 ((ds_restrict_iff_l I ft ft.1).mpr (fun _ h => h)))
  exact Or.inr ((ok_distinct_l Z (fn0_function_l k u.1.1) (fn0_function_l k v.1.1) ord
    ((hw.isOrdinal k).mem hn) st).imp (fun h => ⟨s,t,u,v,h⟩) (fun h => ⟨t,s,v,u,h⟩))

include hw ord in
theoremₛ Sm_first_d.unique_l (hn : M.mem n ω) (u : Sm_first_d ω θ Y F T n x s)
    (v : Sm_first_d ω θ Y F T n x t) : s = t := by
  have no : ¬ Sm_less_d ω θ Y F T n x x := fun ⟨_,_,h,g,lt⟩ => g.2 _ h.1 lt
  exact (u.compare_l Z hw ord hn v).resolve_right fun h => h.elim no no

include hw in
theoremₛ Sm_first_d.cut_l (hn : M.mem n ω) (hm : M.mem m ω) (mn : M.MemberSubset m n)
    (u : Sm_first_d ω θ Y F T n x t) (fs : Fn0_d m θ s) (st : M.MemberSubset s t) :
    Sm_first_d ω θ Y F T m x s := by
  obtain ⟨⟨ft,z,q,fz,fq,zip,br,tz⟩,min⟩ := u
  refine ⟨⟨fs,z,q,fz,fq,zip,br,fun p hp => tz p (st p hp)⟩,?_⟩
  rintro r ⟨fr,v,w,fv,fw,pair,path,rv⟩ ⟨i,a,ia,same,low⟩
  obtain ⟨l,fl,cut,_⟩ := ds_prefix_l I Z hw (fn0_function_l k fv) hn
  have lv := (ds_restrict_iff_l I fl (fn0_function_l k fv).1).mp cut
  have rs := (ds_restrict_iff_l I (fn0_function_l k fr) (fn0_function_l k fv).1).mpr rv
  have ss := (ds_restrict_iff_l I (fn0_function_l k fs) (fn0_function_l k ft).1).mpr st
  have im := (fr.bound_l ia).1
  have ri := ((cut.2 i a).mpr ⟨mn _ im,((rs.2 i a).mp ia).2⟩)
  apply min l ⟨fn0_of_function_l k fl,v,w,fv,fw,pair,path,lv⟩
  refine ⟨i,a,ri,?_,fun b ib => low b ((ss.2 i b).mpr ⟨im,ib⟩)⟩
  intro j ji c jc
  have jm := ((hw.isOrdinal k).mem hm).transitive _ im _ ji
  exact ((ss.2 j c).mp (same j ji c ((rs.2 j c).mpr ⟨jm,((cut.2 j c).mp jc).2⟩))).2

variable {B C P : M.Domain} (prod : M.IsCartesianProduct I C ω B)

include prod in
theoremₛ sm_table_l (θ Y F T : M.Domain) : ∃ P, M.IsSetRelation I P ∧ Sm_table_d ω θ Y F T B P := by
  obtainₛ P,rel,read := ⟪a, b ∈ C | ∃ n ∈ ω, ∃ x ∈ B, ∃ y ∈ B,
    KPair_d(a,n,x) ∧ KPair_d(b,n,y) ∧ Sm_less_d(ω,θ,Y,F,T,n,x,y)⟫ using I
  refine ⟨P,rel.1,fun a b => (read a b).trans ⟨And.right ∘ And.right,?_⟩⟩
  rintro ⟨n,hn,x,hx,y,hy,nx,ny,lt⟩
  exact ⟨(prod a).mpr ⟨n,hn,x,hx,nx⟩,(prod b).mpr ⟨n,hn,y,hy,ny⟩,n,hn,x,hx,y,hy,nx,ny,lt⟩

theoremₛ Sm_table_d.lt_l (h : Sm_table_d ω θ Y F T B P)
    (hn : M.mem n ω) (hx : M.mem x B) (hy : M.mem y B)
    (lt : Sm_less_d ω θ Y F T n x y) : Ss_lt_d P n x y := by
  obtain ⟨a,ax⟩ := I.total n x
  obtain ⟨b,by'⟩ := I.total n y
  exact ⟨a,b,ax,by',(h a b).mpr ⟨n,hn,x,hx,y,hy,ax,by',lt⟩⟩

include hw ord words dc prod in
theoremₛ Sm_table_d.wf_l (h : Sm_table_d ω θ Y F T B P) : Wf_rel_d C P := by
  rintro A sub ⟨a,ha⟩
  obtain ⟨n,hn,x,_,nx⟩ := (prod a).mp (sub _ ha)
  apply Classical.byContradiction
  intro no
  have down p y (hp : M.mem p A) (ny : KPair_d M p n y) :
      ∃ q t, M.mem q A ∧ M.mem t B ∧ KPair_d M q n t ∧ Sm_less_d ω θ Y F T n t y := by
    apply Classical.byContradiction
    intro bad
    refine no ⟨p,hp,fun q hq qp => ?_⟩
    obtain ⟨m,_,t,ht,u,_,mt,mu,h⟩ := (h q p).mp qp
    obtain ⟨rfl,rfl⟩ := I.injective ny mu
    exact bad ⟨q,t,hq,ht,mt,h⟩
  letₛ D := ⟪u ∈ H | ∃ q ∈ A, ∃ t ∈ B, KPair_d(q,n,t) ∧ Sm_first_d(ω,θ,Y,F,T,n,t,u)⟫
  have point p t u (hp : M.mem p A) (ht : M.mem t B) (nt : KPair_d M p n t)
      (first : Sm_first_d ω θ Y F T n t u) : M.mem u D :=
    (hD u).mpr ⟨(words u).mpr ⟨n,hn,fn0_function_l k first.1.1⟩,p,hp,t,ht,nt,first⟩
  obtain ⟨q,t,hq,ht,nt,u,_,first,_⟩ := down a x ha nx
  obtain ⟨v,hv,min⟩ := sm_least_l Z hw words dc hn (A := D)
    (fun w h => ((hD w).mp h).2.elim fun _ g => g.2.elim fun _ j => j.2.2.1.1)
    ⟨u,point q t u hq ht nt first⟩
  obtain ⟨_,p,hp,y,_,ny,best⟩ := (hD v).mp hv
  obtain ⟨r,z,hr,hz,nz,w,l,fw,fl,lt⟩ := down p y hp ny
  exact min w (point r z w hr hz nz fw) (fl.unique_l Z hw ord hn best ▸ lt)

end YesMetaZFC.SetTheory.Descriptive
