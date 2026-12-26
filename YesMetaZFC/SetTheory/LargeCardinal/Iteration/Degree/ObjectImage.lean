import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.PersistentGap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLineBlock

/-! # 严格低级投射的对象像与缺表反射
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i x y r A V n z t h H : M.Domain}
variable {D q p u w β E B L Q T U W G ρ σ τ θ K C l : M.Domain}

section
variable (l : M.Models KP) in
/-- 在严格低级，投射或按对象取像，或两边都等于全高度。
在投射处若参数像有表，原参数已经有表。 -/
set_predicate Ild_object_d / ild_object_m (j X D ρ Y E τ) in M using l,l.1 :=
  ⟪(rd_entry0_sat_l(ρ,τ,j) ∨ (Ra_height_d(ρ,X) ∧ Ra_height_d(τ,Y))) ∧
    ∀ p q V, rd_entry0_sat_l(p,q,j) → Rth_at_d(E,τ,q,V) → ∃ T, Rth_at_d(D,ρ,p,T)⟫

variable (l : M.Models KP) in
/-- 每条站间箭头的低级投射和缺表条件。 -/
set_predicate Ild_objects_d / ild_objects_m (ω G H P n) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i X A f c R θ D ρ, Ild_row_d(ω,H,P,n,i,X,A,f,c,R,θ,D,ρ) →
    ∀ t U C g e S β E τ j, Ild_row_d(ω,H,P,n,t,U,C,g,e,S,β,E,τ) →
      It_map_d(G,i,t,j) → Ild_object_d(j,X,D,ρ,U,E,τ)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

/-- 缺失在每条箭头下持续，极限投射就不能越过各站给出的截面。 -/
theoremₛ Ild_objects_d.no_jump_l (hw : M.IsOmega ω) (obj : Ild_objects_d k ω G H P n) :
    ¬ Ild_jump_d k ω G H P n := by
  intro jump
  haveₛ⟨i,X,A,f,c,R,θ,D,ρ,src,_,_,⟨p,px,miss⟩,gain⟩ := jump.gain_l Z sys hw
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,row,edge,_,pq,hit⟩ := gain _ px
  have keep := obj _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ _ _ _ _ row edge
  haveₛ⟨T,tab⟩ := keep.2 _ _ _ pq hit
  exact miss T tab

variable (hw : M.IsOmega ω) (sy : Spred_d I e Y B S) (ht : Ra_height_d β Y)
    (dst : Rth_level_d k ω e Y β n E τ) (exact' : Ild_exact_d k ω H P n E τ)
include hw sy ht dst exact'

/-- 若某站的投射作为对象一路取像，则它在极限也作为对象取像。
用任意目标元素的后站代表比较两个截面，无须该元素来自原站。 -/
theoremₛ Ild_limit_d.aligned_l (src : Ild_row_d k ω H P n i X A f c R θ D ρ)
    (rx : M.mem ρ X) (aligned : Ild_aligned_d k ω G H P n i ρ) : Rd_entry_d ρ τ f := by
  haveₛ⟨_,oy,ly⟩ := sys.level
  haveₛ⟨y,yy,ry⟩ := (sys.elementary_l Z src.1 src.2.1 sy).inject.1.2.2 _ rx
  have sub := dst.bound_subset_l ht (ht.nonempty_limit_l Z oy ly yy).1
  have eq : y = τ := by
    refine Z.1.eq_of_same_members _ _ fun z => ?_
    by_cases zy : M.mem z Y
    · haveₛ⟨t,U,C,g,j,w,leg,edge,wz⟩ := sys.later src.1 z zy
      haveₛ⟨u,Q,γ,V,σ,row⟩ := sys.row_l Z hw dst.unfold_l.1 leg
      have rs := aligned _ _ _ _ _ _ _ _ _ _ row edge
      have sy' := sys.commutes_l Z src.1 leg edge rs ry
      have map := (sys.elementary_l Z leg row.2.1 sy).s0_l I
      exact (map.mem_l k row.2.1 sy wz sy').symm.trans (exact' _ _ _ _ _ _ _ _ _ row _ _ wz).1
    exact iff_of_false (fun h => zy (ja_value_trans_l K ly _ yy _ h)) (fun h => zy (sub _ h))
  exact eq ▸ ry

/-- 站间保持对象投射时，包括满高度情形在内的极限计算。 -/
theoremₛ Ild_limit_d.value_l (obj : Ild_objects_d k ω G H P n)
    (src : Ild_row_d k ω H P n i X A f c R θ D ρ) :
    Rd_entry_d ρ τ f ∨ (Ra_height_d ρ X ∧ Ra_height_d τ Y) := by
  haveₛ⟨_,oa,lx⟩ := (sys.leg src.1).1
  haveₛ⟨_,xx⟩ := src.2.1.1.2.1
  have ot := (src.2.2.1.nonempty_limit_l Z oa lx xx).1
  rcases src.2.2.2.unfold_l.2.1.1 with eq | ⟨rt,_⟩
  · have height : Ra_height_d ρ X := eq.symm ▸ src.2.2.1
    refine .inr ⟨height,fun y => ?_⟩
    haveₛ⟨_,oy,ly⟩ := sys.level
    haveₛ⟨_,yy⟩ := sy.1.2.1
    have ob := (ht.nonempty_limit_l Z oy ly yy).1
    by_cases yY : M.mem y Y
    · haveₛ⟨t,U,C,g,j,w,leg,edge,wy⟩ := sys.later src.1 y yY
      haveₛ⟨u,Q,γ,V,σ,row⟩ := sys.row_l Z hw dst.unfold_l.1 leg
      rcases (obj _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ _ _ _ _ row edge).1 with rs | ⟨_,full⟩
      · have rx := (sys.arrow_l Z src row edge).inject.1.input_mem_of_pairMember rs
        exact (KP.mem_irrefl_d k ρ ((height _).mpr ⟨rx,eq.symm ▸ ot⟩)).elim
      have bound := (exact' _ _ _ _ _ _ _ _ _ row _ _ wy).1
      have same : σ = γ := Z.1.eq_of_same_members _ _ fun x => (full x).trans (row.2.2.1 x).symm
      subst σ
      exact bound.symm.trans ((sys.ordinal_l Z row sy ht wy).trans (ht y))
    exact iff_of_false (fun h => yY (dst.bound_subset_l ht ob _ h)) (fun h => yY h.1)
  have rx := ((src.2.2.1 _).mp rt).1
  refine .inl (sys.aligned_l Z hw sy ht dst exact' src rx ?_)
  intro t U C g u Q γ V σ j row edge
  rcases (obj _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ _ _ _ _ row edge).1 with rs | ⟨height,_⟩
  · exact rs
  exact (KP.mem_irrefl_d k ρ ((height _).mpr ⟨rx,ot.mem rt⟩)).elim
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

/-- 在任意一个后站表示新表，再从该站反射表的存在性。
这里不要求这份新表就在原站投影的像中。 -/
theoremₛ Ild_limit_d.object_l (hw : M.IsOmega ω) (sy : Spred_d I e Y B S)
    (ht : Ra_height_d β Y) (dst : Rth_level_d k ω e Y β n E τ)
    (tabs : Ild_tables_d k ω H P n E) (exact' : Ild_exact_d k ω H P n E τ)
    (obj : Ild_objects_d k ω G H P n) (src : Ild_row_d k ω H P n i X A f c R θ D ρ) :
    Ild_object_d f X D ρ Y E τ := by
  refine ⟨sys.value_l Z hw sy ht dst exact' obj src,?_⟩
  intro p q V pq hit
  haveₛ⟨_,oy,ly⟩ := sys.level
  have fn := (sys.elementary_l Z src.1 src.2.1 sy).inject.1
  have ob := (ht.nonempty_limit_l Z oy ly (fn.output_mem_of_pairMember pq)).1
  haveₛ⟨tb,_,vy,_⟩ := (dst.entry_l Z hw ob).mp hit
  haveₛ⟨t,U,C,g,j,W,leg,edge,wv⟩ := sys.later src.1 V vy
  haveₛ⟨u,Q,γ,L,σ,row⟩ := sys.row_l Z hw dst.unfold_l.1 leg
  rcases sys.value_l Z hw sy ht dst exact' obj row with st | ⟨_,height⟩
  · have step := (sys.arrow_l Z src row edge).inject.1
    haveₛ⟨r,_,pr⟩ := step.2.2 _ (fn.input_mem_of_pairMember pq)
    have rq := sys.commutes_l Z src.1 leg edge pr pq
    exact (obj _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ _ _ _ _ row edge).2 _ _ _ pr
      ((tabs.table_l row st rq wv).mpr hit)
  exact (KP.mem_irrefl_d k τ ((height _).mpr ((ht _).mp tb))).elim

/-- 两个方向都能沿交换三角形计算，故达到全高度的站也无须额外前提。 -/
theoremₛ Ild_limit_d.cut_table_l (hw : M.IsOmega ω) (sy : Spred_d I e Y B S)
    (ht : Ra_height_d β Y) (dst : Rth_level_d k ω e Y β n E τ)
    (tabs : Ild_tables_d k ω H P n E) (exact' : Ild_exact_d k ω H P n E τ)
    (obj : Ild_objects_d k ω G H P n) (src : Ild_row_d k ω H P n i X A f c R θ D ρ)
    (pq : Rd_entry_d p q f) : (∃ T, Rth_at_d D ρ p T) ↔ ∃ W, Rth_at_d E τ q W := by
  have keep := sys.object_l Z hw sy ht dst tabs exact' obj src
  refine ⟨?_,fun ⟨_,hit⟩ => keep.2 _ _ _ pq hit⟩
  rintro ⟨T,hit⟩
  haveₛ⟨_,oa,lx⟩ := (sys.leg src.1).1
  have fn := (sys.elementary_l Z src.1 src.2.1 sy).inject.1
  have ot := (src.2.2.1.nonempty_limit_l Z oa lx (fn.input_mem_of_pairMember pq)).1
  haveₛ⟨rt,_,tx,_⟩ := (src.2.2.2.entry_l Z hw ot).mp hit
  haveₛ⟨W,_,tw⟩ := fn.2.2 _ tx
  rcases keep.1 with rs | ⟨height,_⟩
  · exact ⟨W,(tabs.table_l src rs pq tw).mp hit⟩
  exact (KP.mem_irrefl_d k ρ ((height _).mpr ((src.2.2.1 _).mp rt))).elim

end YesMetaZFC.SetTheory.LargeCardinal
