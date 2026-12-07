import YesMetaZFC.SetTheory.Pmax.Closure.LimitRowCuts
import YesMetaZFC.SetTheory.Pmax.Closure.MemberRows

/-! # 原共同商中的实际同时后继行表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal FilterZF
universe u
variable {M : Structure.{u}}

set_predicate Cl_raw_row_d / cl_raw_row_m (δ N P C T i D) in M using (Extensional M) :=
  ⟪∃ Y g b, rd_entry0_sat_l(i,Y,N) ∧ rd_entry0_sat_l(g,b,P) ∧
    (∀ n y, rd_entry0_sat_l(n,y,g) ↔ n ∈ δ ∧ Formula.satisfies_extensionalEq_iff_eq(y,Y)) ∧
    ∀ x, x ∈ D ↔ x ∈ C ∧ rd_entry0_sat_l(x,b,T)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同一个原商中，临界初段属于每个后继行，较早行是较晚行中实际对象的全部成员。 -/
structure Cl_raw_row_table_d (ω δ N C T P G D k b B : M.Domain) : Prop where
  function : M.IsSetFunction I D ∧ M.IsDomainOf I ω D
  critical_const : ∀ n y, Rd_entry_d n y k ↔ M.mem n δ ∧ y = δ
  read : ∀ i Y Y', Rd_entry_d i Y N → Rd_entry_d i Y' D →
    Cl_initial_d Y' C T ∧ (∀ x, M.mem x Y' ↔ ∃ f, M.mem f G ∧ Fn0_d δ Y f ∧ Rd_entry_d f x P)
  member_row : ∀ i j Y Y' W', M.mem i j → Rd_entry_d i Y N → Rd_entry_d i Y' D → Rd_entry_d j W' D →
    ∃ g a, Rd_entry_d g a P ∧ M.mem a W' ∧
      (∀ n y, Rd_entry_d n y g ↔ M.mem n δ ∧ y = Y) ∧
      ∀ x, M.mem x Y' ↔ M.mem x W' ∧ Rd_entry_d x a T
  critical : ∀ i Y', Rd_entry_d i Y' D → Rd_entry_d k b P ∧ M.mem b Y' ∧
    Cl_initial_d B Y' T ∧ (∀ x, M.mem x B ↔ M.mem x Y' ∧ Rd_entry_d x b T)

/-- 在实际商投影中收集所有成员截面。临界初段的识别在整张行表上使用同一张图。 -/
theorem Cl_limit_row_table_d.raw_rows_l {ω Ω z δ a E F N J X U R G c P C T k b B : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (base : Base_d δ U) (rel : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (kb : Rd_entry_d k b P)
    (read : ∀ n y, Rd_entry_d n y k ↔ M.mem n δ ∧ y = δ)
    (cut : ∀ x, M.mem x B ↔ M.mem x C ∧ Rd_entry_d x b T) :
    ∃ D, Cl_raw_row_table_d CM ω δ N C T P G D k b B := by
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  have info i Y (iy : Rd_entry_d i Y N) : M.TransitiveSet Y ∧ M.mem δ Y ∧ M.IsOrdinal δ := by
    obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp ((h.models.2 i).mpr ⟨Y,iy⟩)
    obtain_dep ⟨_,_,_,src,_⟩ := h.theory i Y L iy il
    exact ⟨src.transitive,src.kappa_mem,src.limit.1⟩
  have own {i Y} (iy : Rd_entry_d i Y N) : M.mem Y X := by
    have iw := (h.models.2 i).mpr ⟨Y,iy⟩
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iw
    obtain_dep ⟨W,jW⟩ := (h.models.2 j).mp jw
    obtain_dep ⟨V,jV⟩ := (h.ideals.2 j).mp jw
    exact (h.union Y).mpr ⟨j,jw,W,jW,(h.link s.predecessor_mem iy il jW jV).1⟩
  obtain_dep ⟨Y,oy⟩ := (h.models.2 o).mp ow
  have kX := (h.union δ).mpr ⟨o,ow,Y,oy,(info o Y oy).2.1⟩
  have cover := cl_kp_cover_chain_l Z (hw.isOrdinal K) ⟨o,ow⟩ h.models.1 h.models.2 h.union
    (fun _ _ _ _ => Cl_limit_row_table_d.nested_l CM h) (fun i Y iy => by
      obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp ((h.models.2 i).mpr ⟨Y,iy⟩)
      obtain_dep ⟨c,R,B,src,sep,_⟩ := h.theory i Y L iy il
      exact_pack ⟨c,R,src.transitive,src.model,src.kp,sep⟩)
  have section_l i Y (iy : Rd_entry_d i Y N) :=
    cl_member_row_l Z cover base rel pool model kX (own iy) (info i Y iy).1 ⟨δ,(info i Y iy).2.1⟩
  let φ : BinarySchema 5 := {
    code := closedₛ[cl_raw_row_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl] cl_raw_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  let ρ : Env M 5 := ⟨fun i => [δ,N,P,C,T].get i,fun _ => C⟩
  have sat i S : φ.denote ρ i S ↔ Cl_raw_row_d δ N P C T i S := readₛ cl_raw_row_sat_l Z.1 ..
  obtain_dep ⟨_,D,fn,chosen⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun i iw => by
    obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨g,s,A,gs,constant,read,_,_⟩ := section_l i Y iy
    exact ⟨A,(sat i A).mpr ⟨Y,g,s,iy,gs,constant,read⟩⟩)
  have recover i Y A (iy : Rd_entry_d i Y N) (ia : Rd_entry_d i A D) :
      ∃ g s, Rd_entry_d g s P ∧ (∀ n y, Rd_entry_d n y g ↔ M.mem n δ ∧ y = Y) ∧
        (∀ x, M.mem x A ↔ M.mem x C ∧ Rd_entry_d x s T) ∧
        Cl_initial_d A C T ∧ (∀ x, M.mem x A ↔ ∃ f, M.mem f G ∧ Fn0_d δ Y f ∧ Rd_entry_d f x P) := by
    obtain_dep ⟨Y',g,s,iy',gs,cg,ra⟩ := (sat i A).mp (chosen i A ia)
    have ey := h.models.1.2 i Y' Y iy' iy
    subst Y'
    obtain_dep ⟨t,d,B,td,ct,rb,init,read⟩ := section_l i Y iy
    have gt := Z.1.eq_of_same_members g t (fun x => by
      constructor
      · intro xg
        obtain_dep ⟨n,_,y,_,tag⟩ := (model.map.functions g (model.map.projection.input_mem_of_pairMember gs)).1 x xg
        obtain_dep ⟨p,tg,pt⟩ := (ct n y).mpr ((cg n y).mp ⟨x,tag,xg⟩)
        exact kpair_unique_l M Z.1 tg tag ▸ pt
      · intro xt
        obtain_dep ⟨n,_,y,_,tag⟩ := (model.map.functions t (model.map.projection.input_mem_of_pairMember td)).1 x xt
        obtain_dep ⟨p,tg,pg⟩ := (cg n y).mpr ((ct n y).mp ⟨x,tag,xt⟩)
        exact kpair_unique_l M Z.1 tg tag ▸ pg)
    have sd := model.map.projection.1.2 _ _ _ gs (gt.symm ▸ td)
    have ab := Z.1.eq_of_same_members A B fun x => (ra x).trans (sd.symm ▸ rb x).symm
    exact_pack ⟨g,s,gs,cg,ra,ab.symm ▸ init,ab.symm ▸ read⟩
  refine_pack ⟨D,⟨fn.1,fn.2.1⟩,read,fun i Y A iy ia => ?_,?_,?_⟩
  · obtain_dep ⟨_,_,_,_,_,h⟩ := recover i Y A iy ia
    exact h
  · intro i j Y A B ij iy ia jb
    obtain_dep ⟨W,jw⟩ := (h.models.2 j).mp (fn.input_mem_of_pairMember jb)
    obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp ((h.models.2 i).mpr ⟨Y,iy⟩)
    obtain_dep ⟨V,jv⟩ := (h.ideals.2 j).mp (fn.input_mem_of_pairMember jb)
    have yW := (h.link ij iy il jw jv).1
    obtain_dep ⟨g,s,gs,cg,ra,_,ma⟩ := recover i Y A iy ia
    obtain_dep ⟨_,_,_,_,_,init,mb⟩ := recover j W B jw jb
    have gf : Fn0_d δ W g := (model.map.functions g (model.map.projection.input_mem_of_pairMember gs)).retarget_l
      (fun i y iy => ((cg i y).mp iy).2.symm ▸ yW)
    have sB := (mb s).mpr ⟨g,model.map.projection.input_mem_of_pairMember gs,gf,gs⟩
    exact_pack ⟨g,s,gs,sB,cg,fun x => (ra x).trans ⟨fun ⟨xc,xs⟩ => ⟨init.2 s sB x xc xs,xs⟩,
      fun ⟨xb,xs⟩ => ⟨init.1 x xb,xs⟩⟩⟩
  · intro i A ia
    obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp (fn.input_mem_of_pairMember ia)
    obtain_dep ⟨_,_,_,_,_,init,ma⟩ := recover i Y A iy ia
    have kf := model.map.functions k (model.map.projection.input_mem_of_pairMember kb)
    have kY := kf.retarget_l (fun n y ny => ((read n y).mp ny).2.symm ▸ (info i Y iy).2.1)
    have bA := (ma b).mpr ⟨k,model.map.projection.input_mem_of_pairMember kb,kY,kb⟩
    have spec x : M.mem x B ↔ M.mem x A ∧ Rd_entry_d x b T := (cut x).trans
      ⟨fun ⟨xc,xb⟩ => ⟨init.2 b bA x xc xb,xb⟩,fun ⟨xa,xb⟩ => ⟨init.1 x xa,xb⟩⟩
    have trans x (xb : M.mem x B) y (ya : M.mem y A) (yx : Rd_entry_d y x T) : Rd_entry_d y b T := by
      obtain_dep ⟨f,fx⟩ := (model.map.range x).mp (init.1 x ((spec x).mp xb).1)
      obtain_dep ⟨g,gy⟩ := (model.map.range y).mp (init.1 y ya)
      have fy := (model.relation g f y x gy fx).mp yx
      have fb := (model.relation f k x b fx kb).mp ((spec x).mp xb).2
      exact (model.relation g k y b gy kb).mpr (cl_rp_ord_trans_l Z base rel
        (model.map.functions f (model.map.projection.input_mem_of_pairMember fx))
        (fun _ t ht => ((read _ t).mp ht).2.symm ▸ (info i Y iy).2.2) fy fb)
    exact ⟨kb,bA,⟨fun x hx => ((spec x).mp hx).1,fun x xb y ya yx => (spec y).mpr ⟨ya,trans x xb y ya yx⟩⟩,spec⟩

/-- 任意许可的共同正规超滤子同时产生全部原始后继行，以及每行共用的可数良序初段。 -/
theorem Cl_limit_row_table_d.simultaneous_raw_l {ω Ω z δ a E F N J X U : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (sub : M.MemberSubset U X) (ultra : Sf_ultra_d X δ U) (norm : Cl_normal_d X δ U)
    (avoid : ∀ j V A, Rd_entry_d j V J → M.mem A V → ¬ M.mem A U) :
    ∃ W R G c P C T k b B Θ e D,
      (∀ θ, M.mem θ W ↔ ∃ j Y, Rd_entry_d j Y N ∧ ∀ x, M.mem x θ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f) ∧
      Rp_model_d I δ X U R c G P C T ∧ Cl_raw_row_table_d CM ω δ N C T P G D k b B ∧
      M.IsUnionOf Θ W ∧ M.IsOrdinal Θ ∧ Wc_iso_d B T Θ e ∧ M.CardinalLessOrEqual I Θ ω ∧
      WellFounded (fun x y : {x // M.mem x B} => Rd_entry_d x.val y.val T) := by
  obtain_dep ⟨W,R,G,c,P,C,T,k,b,B,Θ,e,heights,rel,pool,model,kb,read,cut,un,ord,iso,count⟩ :=
    Cl_limit_row_table_d.initial_l CM wf hw zero ef h sub ultra norm avoid
  obtain_dep ⟨D,rows⟩ := Cl_limit_row_table_d.raw_rows_l CM hw h ultra.base rel pool model kb read cut
  exact_pack ⟨W,R,G,c,P,C,T,k,b,B,Θ,e,D,heights,rel,pool,model,rows,un,ord,iso,count,
    il_relation_external_wf_l Z wf (iso.well_founded_l K)⟩

end YesMetaZFC.SetTheory.Pmax
