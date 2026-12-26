import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ContinuousTable
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasurePairTree
open scoped YesMetaZFC.Tactic.Slim

/-! # 由有限判定表生成连续原像树

字母为 (输入数字，原树字母)。只在一条判定的输入段与被检查的
原树坐标都可见时才检查它。树本身在扩张中不必增添节点。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Tj_link_d / tj_link_m (J u v) in M :=
  ⟪∀ s t, Rd_entry_d(s,t,J) → s ⊆ u → ∀ i a, Rd_entry_d(i,a,t) →
    ∀ p, Rd_entry_d(i,p,v) → ∃ b, KPair_d(p,a,b)⟫

set_predicate Tj_tree_d / tj_tree_m (ω F J Y T K R) in M :=
  ⟪∀ w, w ∈ R ↔ w ∈ K ∧ ∃ n ∈ ω, ∃ u ∈ F, ∃ v ∈ T,
    Fn0_d(n,ω,u) ∧ Fn0_d(n,Y,v) ∧ Td_zip_d(u,v,w) ∧ Tj_link_d(J,u,v)⟫

variable {ω F J Y Γ D H K T R : M.Domain}
    (hw : M.IsOmega ω) (tab : Tj_table_d Z ω F J)
    (pair : M.IsCartesianProduct I Y ω Γ) (space : Fseq_space_d I ω Y D)
    (prod : M.IsCartesianProduct I H ω Y) (words : Fseq_space_d I ω H K)
    (tree : Tree_d D T)

include tab space prod words tree in
theoremₛ tj_tree_l : ∃ R, Tree_d K R ∧ Tj_tree_d ω F J Y T K R := by
  obtainₛ R,read := ⟪w ∈ K | ∃ n ∈ ω, ∃ u ∈ F, ∃ v ∈ T,
    Fn0_d(n,ω,u) ∧ Fn0_d(n,Y,v) ∧ Td_zip_d(u,v,w) ∧ Tj_link_d(J,u,v)⟫
  refine ⟨R,⟨fun w h => ((read _).mp h).1,?_⟩,read⟩
  intro w hw q qk qw
  obtain ⟨_,n,_,u,_,v,vt,fu,fv,zip,link⟩ := (read w).mp hw
  obtain ⟨m,mw,qf⟩ := (words q).mp qk
  have fq := fn0_of_function_l k qf
  obtain ⟨x,y,fx,fy,xy⟩ := tp_zip_decode_l Z prod fq
  obtain ⟨xu,yv⟩ := (xy.subset_l Z fx fy fq zip).mp qw
  have yf := (space y).mpr ⟨m,mw,fn0_function_l k fy⟩
  refine (read q).mpr ⟨qk,m,mw,x,(tab.space x).mpr ⟨m,mw,fn0_function_l k fx⟩,y,
    tree.2 v vt y yf yv,fx,fy,xy,?_⟩
  intro s t st sx i a ia p ip
  exact link s t st (fun z h => xu _ (sx _ h)) i a ia p (ip.elim fun z h => ⟨z,h.1,yv _ h.2⟩)

variable (ZN : N.Models ZF) (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "I₁" => kp_pair_l (ZF.modelsKP ZN)

include tab ZN ei ef in
theoremₛ tj_link_image_l {u v} (fv : M.IsSetRelation I v) :
    Tj_link_d J u v ↔ Tj_link_d (e J) (e u) (e v) := by
  have edge := image_entry_iff_l e ei ef (KP.exists_pair k) ZN.1
  constructor
  · intro h s t st su i a ia p ip
    obtain ⟨s,t,hst,rfl,rfl⟩ := (image_entries_l e ef tab.graph _ _).mp st
    obtain ⟨_,_,ft⟩ := (tab.space t).mp (tab.bound _ _ hst).2
    obtain ⟨i,a,hia,rfl,rfl⟩ := (image_entries_l e ef ft.1.1 _ _).mp ia
    obtain ⟨i',p,hip,eq,rfl⟩ := (image_entries_l e ef fv _ _).mp ip
    obtain rfl := ei eq
    obtain ⟨b,pb⟩ := h _ _ hst ((image_subset_iff_l e ei ef).mp su) _ _ hia _ hip
    exact ⟨e b,image_kpair_l e ef pb⟩
  · intro h s t st su i a ia p ip
    obtain ⟨b,hb⟩ := h _ _ ((edge _ _ _).mp st) ((image_subset_iff_l e ei ef).mpr su)
      _ _ ((edge _ _ _).mp ia) _ ((edge _ _ _).mp ip)
    obtain ⟨a',b',ab,eq,_⟩ := image_kpair_pull_l k ZN.1 e ei ef hb
    exact ⟨b',ei eq ▸ ab⟩

include tab space words tree ZN ei ef in
theoremₛ Tj_tree_d.image_l (cut : Tj_tree_d ω F J Y T K R) :
    Tj_tree_d (e ω) (e F) (e J) (e Y) (e T) (e K) (e R) := by
  have mem {a b} := @image_member_l M N e ei ef a b
  have mv := rq_fn_image_l Z ZN e ei ef
  have agree {u v w} (hu : M.mem u F) (hv : M.mem v T) (hw : M.mem w K) :
      Td_zip_d u v w ∧ Tj_link_d J u v ↔ Td_zip_d (e u) (e v) (e w) ∧ Tj_link_d (e J) (e u) (e v) := by
    obtain ⟨_,_,fu⟩ := (tab.space _).mp hu
    obtain ⟨_,_,fv⟩ := (space _).mp (tree.1 _ hv)
    obtain ⟨_,_,fw⟩ := (words _).mp hw
    exact and_congr (rq_zip_image_l Z ZN e ei ef fu.1.1 fv.1.1 fw.1.1)
      (tj_link_image_l Z tab ZN e ei ef fv.1.1)
  intro w
  constructor
  · intro wr
    obtain ⟨w,h,rfl⟩ := (ef _ _).mp wr
    obtain ⟨wk,n,hn,u,hu,v,hv,fu,fv,both⟩ := (cut _).mp h
    exact ⟨mem.mpr wk,e n,mem.mpr hn,e u,mem.mpr hu,e v,mem.mpr hv,(mv _ _ _).mp fu,(mv _ _ _).mp fv,
      (agree hu hv wk).mp both⟩
  · rintro ⟨wk,n,hn,u,hu,v,hv,fu,fv,both⟩
    obtain ⟨w,w₀,rfl⟩ := (ef _ _).mp wk
    obtain ⟨n,n₀,rfl⟩ := (ef _ _).mp hn
    obtain ⟨u,u₀,rfl⟩ := (ef _ _).mp hu
    obtain ⟨v,v₀,rfl⟩ := (ef _ _).mp hv
    exact mem.mpr ((cut _).mpr ⟨w₀,n,n₀,u,u₀,v,v₀,(mv _ _ _).mpr fu,(mv _ _ _).mpr fv,
      (agree u₀ v₀ w₀).mpr both⟩)

end YesMetaZFC.SetTheory.LargeCardinal
