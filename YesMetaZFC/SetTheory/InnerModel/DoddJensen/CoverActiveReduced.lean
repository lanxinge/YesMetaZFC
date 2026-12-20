import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveCollapse

/-! # 坍塌端点和临界列的精确高度

旧壳里的低序数严格小于下一临界点，故列的坍塌像仍共尾。
等长取到 θ 时由两个方向的保序性得到 β = θ。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n i j l x y z w : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h l)
include r

theoremₛ trans_l : M.TransitiveSet r.R := ja_value_trans_l K r.layer

theoremₛ delta_l : Ra_delta_map_d k r.R W r.e := by
  obtain_dep ⟨_,_,_,_,src,dst,f⟩ := r.embedding
  exact ⟨f.inject,fun {_ _} dp cp =>
    (f.s0_l I).base_l I k src dst (r.trans_l Z) (h.t.base_l Z).trans dp cp⟩

theoremₛ mem_l (xz : Rd_entry_d x z r.e) (yw : Rd_entry_d y w r.e) : M.mem x y ↔ M.mem z w := by
  transferₛ via (r.delta_l Z).delta using [xz,yw] reading Formula.satisfies_mem_iff

theoremₛ pred_l (xz : Rd_entry_d x z r.e) : M.mem x r.D ↔ M.mem z V := by
  obtain_dep ⟨_,_,_,_,src,dst,f⟩ := r.embedding
  exact ((f.s0_l I).pred_l k src dst xz).trans
    ((ra_cut_iff_l.mp h.t.cut z).trans (and_iff_right (f.inject.1.output_mem_of_pairMember xz)))

theoremₛ omega_l : M.mem ω r.β :=
  (r.cut (r.fixed _ h.mark.naturals)).mpr (h.low _ (h.height.transitive _ h.mark.small _ h.mark.naturals))

theoremₛ original_l (ix : Rd_entry_d i x r.c) :
    ∃ z, Rd_entry_d i z h.r.N ∧ Rd_entry_d x z r.e := by
  obtain_dep ⟨z,_,iz⟩ := h.r.column.2.1 i (r.length _ (r.column.bound_l ix).1)
  exact ⟨z,iz,r.point ix iz⟩

theoremₛ inc_l (ij : M.mem i j) (ix : Rd_entry_d i x r.c) (jy : Rd_entry_d j y r.c) : M.mem x y := by
  obtain_dep ⟨_,iz,xz⟩ := r.original_l Z ix
  obtain_dep ⟨_,jw,yw⟩ := r.original_l Z jy
  exact (r.mem_l Z xz yw).mpr (h.r.inc_l Z ij iz jw)

theoremₛ cofinal_l (xb : M.mem x r.β) : ∃ i y, M.mem i l ∧ Rd_entry_d i y r.c ∧ M.mem x y := by
  obtain_dep ⟨z,za,xz⟩ := r.onto.1.1.2.2 x (r.tall x xb)
  obtain_dep ⟨i,A,il,a,za'⟩ := r.span.earlier_l Z h.t r.limit za
  obtain_dep ⟨y,_,iy⟩ := r.column.2.1 i il
  obtain_dep ⟨w,iw,yw⟩ := r.original_l Z iy
  exact ⟨i,y,il,iy,(r.mem_l Z xz yw).mpr (h.cutoff_l Z a iw za' ((r.cut xz).mp xb))⟩

theoremₛ cont_l (li : M.IsLimitOrdinal i) (ix : Rd_entry_d i x r.c) (wy : M.mem w x) :
    ∃ j y, M.mem j i ∧ Rd_entry_d j y r.c ∧ M.mem w y := by
  obtain_dep ⟨z,iz,xz⟩ := r.original_l Z ix
  obtain_dep ⟨v,_,wv⟩ := r.onto.1.1.2.2 w
    (r.trans_l Z x (r.onto.1.1.input_mem_of_pairMember xz) w wy)
  obtain_dep ⟨j,u,ji,ju,vu⟩ := (h.r.cont_l Z li iz v).mp ((r.mem_l Z wv xz).mp wy)
  obtain_dep ⟨y,_,jy⟩ := r.column.2.1 j (r.limit.1.transitive i (r.column.bound_l ix).1 j ji)
  exact ⟨j,y,ji,jy,(r.mem_l Z wv (r.point jy ju)).mpr vu⟩

theoremₛ limit_l : M.IsLimitOrdinal r.β := by
  refine ⟨r.ordinal,⟨ω,r.omega_l Z⟩,?_⟩
  intro x xb
  obtain_dep ⟨_,y,_,iy,xy⟩ := r.cofinal_l Z xb
  exact ⟨y,(r.column.bound_l iy).2,xy⟩

theoremₛ height_l (full : l = θ) : r.β = θ := by
  rcases KP.ordinal_trichotomy_l k r.ordinal h.t.ordinal with eq | lt | gt
  · exact eq
  · obtain_dep ⟨x,xb,bx⟩ := r.column.2.1 r.β (full.symm ▸ lt)
    exact (nm_no_drop_l I Z r.limit.1 (fn0_function_l k r.column)
      (fun _ _ _ _ => r.inc_l Z) _ _ bx xb).elim
  · obtain_dep ⟨i,x,_,ix,tx⟩ := r.cofinal_l Z gt
    obtain_dep ⟨z,iz,xz⟩ := r.original_l Z ix
    have le := (r.delta_l Z).ordinal_le_l Z (r.trans_l Z) xz (r.ordinal.mem (r.column.bound_l ix).2)
    exact (KP.mem_irrefl_d k θ (h.t.ordinal.transitive z (h.r.column.bound_l iz).2 θ (le θ tx))).elim

/-- 若端点可见，就反射真实的正规测度阶段，否则 β 是整个序数部。 -/
theoremₛ shape_l : (Dj_stage_d r.β r.R r.D ∧ Rd_entry_d r.β θ r.e) ∨
    (Ra_height_d r.β r.R ∧ Ra_height_d θ W) := by
  by_cases tw : M.mem θ W
  · have wt := (ja_step_spec_l K h.gap.step).2.1
    have st := (h.r.stage_l Z).restrict_l Z h.gap.ordinal h.gap.level
      (fun x xw => h.gap.inside x (wt x xw)) tw h.t.cut
    obtain_dep ⟨_,_,_,_,src,dst,f⟩ := r.embedding
    have same : Ra_cut_d h.t.V W h.t.V :=
      ⟨fun x hx => ⟨(h.t.cut.1 x hx).1,hx⟩,fun _ _ h => h⟩
    obtain_dep ⟨b,s,bt⟩ := st.pullback_l Z ⟨same,dst⟩ r.index r.layer src f
    have eq : b = r.β := by
      apply Z.1.eq_of_same_members
      intro x
      constructor
      · intro xb
        obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 x (r.trans_l Z b s.index x xb)
        exact (r.cut xy).mpr ((r.mem_l Z xy bt).mp xb)
      · intro xb
        obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 x (r.tall x xb)
        exact (r.mem_l Z xy bt).mpr ((r.cut xy).mp xb)
    exact .inl (eq ▸ And.intro s bt)
  have ht := dj_ordinal_section_l k h.t.ordinal (h.t.base_l Z).trans h.t.tall tw
  refine .inr ⟨?_,ht⟩
  intro x
  refine ⟨fun xb => ⟨r.tall x xb,r.ordinal.mem xb⟩,?_⟩
  rintro ⟨xr,ox⟩
  obtain_dep ⟨y,yw,xy⟩ := (r.delta_l Z).inject.1.2.2 x xr
  have oy : M.IsOrdinal y := by transferₛ from ox via (r.delta_l Z).delta using [xy] reading KP.ord0_sat_l
  exact (r.cut xy).mpr ((ht y).mpr ⟨yw,oy⟩)

end YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
