import YesMetaZFC.SetTheory.Descriptive.Scale.LeastPrefix
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 固定最左分支候选前缀后的截面树

给第二坐标加一个有限初段约束，仍得到同一配对字母表上的树。
沿成员满映射，旧实数有满足约束的分支可直接由截面秩反射。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF) (e : M.Domain → N.Domain)
  (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

private set_predicate Sm_agree_d / sm_agree_m (t s) in M using Z.1 :=
  ⟪∀ i p, Rd_entry_d(i,p,s) → ∃ a b, KPair_d(p,a,b) ∧
    ∀ c, Rd_entry_d(i,c,t) → Formula.satisfies_extensionalEq_iff_eq(c,b)⟫

variable {ω θ Y F T n x t C : M.Domain}

include Z in
private theoremₛ sm_section_l (tree : Tree_d F T) (t : M.Domain) :
    ∃ C, Tree_d F C ∧ ∀ s, M.mem s C ↔ M.mem s T ∧ Sm_agree_d t s := by
  obtainₛ C, sep := ⟪s ∈ T | Sm_agree_d(t,s)⟫
  refine ⟨C,⟨fun s h => tree.1 _ ((sep s).mp h).1,?_⟩,sep⟩
  intro s hs r hr rs
  obtain ⟨ts,ok⟩ := (sep s).mp hs
  exact (sep r).mpr ⟨tree.2 s ts r hr rs,fun i p ip =>
    ok i p (ip.elim fun q h => ⟨q,h.1,rs q h.2⟩)⟩

include Z in
private theoremₛ sm_section_branch_l (hw : M.IsOmega ω) (hn : M.mem n ω)
    (pair : M.IsCartesianProduct I Y ω θ) (space : Fseq_space_d I ω Y F)
    (cut : ∀ s, M.mem s C ↔ M.mem s T ∧ Sm_agree_d t s)
    (fx : Fn0_d ω ω x) (ft : Fn0_d n θ t) :
    Sm_word_d ω θ Y F T n x t ↔ Tp_projection_d I ω ω Y F C x := by
  let k := ZF.modelsKP Z
  rw [tp_zip_branch_l Z pair fx]
  constructor
  · rintro ⟨_,v,q,fv,fq,zip,br,tv⟩
    refine ⟨v,q,fv,fq,zip,fun s hs sq => (cut s).mpr ⟨br s hs sq,fun i p ip => ?_⟩⟩
    obtain ⟨a,b,_,ib,ab⟩ := (zip i p).mp (ip.elim fun r h => ⟨r,h.1,sq r h.2⟩)
    exact ⟨a,b,ab,fun c ic => (fn0_function_l k fv).1.2 i c b
      (ic.elim fun r h => ⟨r,h.1,tv r h.2⟩) ib⟩
  · rintro ⟨v,q,fv,fq,zip,br⟩
    obtain ⟨s,fs,cut₀,_⟩ := ds_prefix_l I Z hw (fn0_function_l k fq) hn
    have ok := ((cut s).mp (br s ((space s).mpr ⟨n,hn,fs⟩)
      ((ds_restrict_iff_l I fs (fn0_function_l k fq).1).mp cut₀))).2
    refine ⟨ft,v,q,fv,fq,zip,fun r hr rq => ((cut r).mp (br r hr rq)).1,?_⟩
    apply Alt_same_d.prefix_l Z (fn0_function_l k ft) (fun _ h => h)
    intro i hi c ic
    obtain ⟨p,_,ip⟩ := fs.2.2 i hi
    obtain ⟨a,b,ab,eq⟩ := ok i p ip
    obtain ⟨_,d,_,id,pair'⟩ := (zip i p).mp ((cut₀.2 i p).mp ip).2
    exact ((eq c ic).trans (kpair_injective_l M ab pair').2).symm ▸ id

include Z ZN ei ef in
private theoremₛ sm_agree_image_l {s} (fs : M.IsSetRelation I s) (ft : M.IsSetRelation I t)
    (prod : ∀ p, (∃ i, Rd_entry_d i p s) → ∃ a b, KPair_d M p a b) :
    Sm_agree_d t s ↔ Sm_agree_d (e t) (e s) := by
  have edge := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  constructor
  · intro h i p ip
    obtain ⟨i,p,ip₀,rfl,rfl⟩ := (image_entries_l e ef fs _ _).mp ip
    obtain ⟨a,b,ab,eq⟩ := h _ _ ip₀
    refine ⟨e a,e b,image_kpair_l e ef ab,fun c ic => ?_⟩
    obtain ⟨j,c,jc,ji,rfl⟩ := (image_entries_l e ef ft _ _).mp ic
    obtain rfl := ei ji
    exact congrArg e (eq c jc)
  · intro h i p ip
    obtain ⟨a,b,ab⟩ := prod p ⟨i,ip⟩
    obtain ⟨u,v,uv,eq⟩ := h _ _ ((edge i p s).mp ip)
    have bv := (kpair_injective_l N (image_kpair_l e ef ab) uv).2
    exact ⟨a,b,ab,fun c ic => ei ((eq (e c) ((edge i c t).mp ic)).trans bv.symm)⟩

include ZN ei ef in
theoremₛ sm_word_image_l (hw : M.IsOmega ω) (wn : N.IsOmega (e ω)) (dc : Dc_d I ω)
    (pair : M.IsCartesianProduct I Y ω θ) (space : Fseq_space_d I ω Y F) (tree : Tree_d F T)
    (hn : M.mem n ω) (fx : Fn0_d ω ω x) (ft : Fn0_d n θ t) :
    Sm_word_d ω θ Y F T n x t ↔ Sm_word_d (e ω) (e θ) (e Y) (e F) (e T) (e n) (e x) (e t) := by
  have k := ZF.modelsKP Z
  have pair' := image_product_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) e ei ef pair
  have space' := image_fseq_l Z ZN e ei ef hw wn space
  obtain ⟨C,tc,cut⟩ := sm_section_l Z tree t
  have cut' s : N.mem s (e C) ↔ N.mem s (e T) ∧ Sm_agree_d (e t) s := by
    have law u (hu : M.mem u T) : Sm_agree_d t u ↔ Sm_agree_d (e t) (e u) := by
      obtain ⟨_,_,fu⟩ := (space u).mp (tree.1 _ hu)
      refine sm_agree_image_l Z ZN e ei ef fu.1.1 (fn0_function_l k ft).1.1 ?_
      rintro p ⟨i,ip⟩
      obtain ⟨a,_,b,_,ab⟩ := (pair p).mp (fu.output_mem_of_pairMember ip)
      exact ⟨a,b,ab⟩
    constructor
    · intro hs
      obtain ⟨s,hc,rfl⟩ := (ef _ _).mp hs
      obtain ⟨st,ok⟩ := (cut s).mp hc
      exact ⟨(image_member_l e ei ef).mpr st,(law s st).mp ok⟩
    · rintro ⟨st,ok⟩
      obtain ⟨s,hs,rfl⟩ := (ef _ _).mp st
      exact (image_member_l e ei ef).mpr ((cut s).mpr ⟨hs,(law s hs).mpr ok⟩)
  have lift := rq_fn_image_l Z ZN e ei ef
  rw [sm_section_branch_l Z hw hn pair space cut fx ft,
    sm_section_branch_l ZN wn ((image_member_l e ei ef).mpr hn) pair' space' cut'
      ((lift _ _ _).mp fx) ((lift _ _ _).mp ft)]
  exact ⟨fun h => h.image_l Z ZN e ei ef pair,
    tp_projection_reflect_l Z ZN e ei ef hw wn dc pair space tc (fn0_function_l k fx)⟩

end YesMetaZFC.SetTheory.Descriptive
