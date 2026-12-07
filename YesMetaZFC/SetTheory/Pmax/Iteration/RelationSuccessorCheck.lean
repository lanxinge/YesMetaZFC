import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelCheck
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationFamilyCheck
import YesMetaZFC.Model.SetTheory.Relations.UltrafilterCheck
import YesMetaZFC.Model.SetTheory.Embedding.FiniteArrowCheck

/-! # 给定原后继的有界商检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
set_predicate Il_rel_data0_d / il_rel_data0_m (X R κ H E t A U a F p B T j) in M using kp, kp.1 :=
  ⟪Fn0_d(E,X,t) ∧
    (∀ s ∈ E, ∀ x ∈ X, rd_entry0_sat_l(s,x,t) → rd_entry0_sat_l(x,κ,R)) ∧
    (∀ x ∈ X, rd_entry0_sat_l(x,κ,R) → ∃ s ∈ E, rd_entry0_sat_l(s,x,t)) ∧
    Rt_traces0_d(X,X,E,t,R,A) ∧ Rul0_d(E,A,U) ∧ Rt_traces0_d(H,X,E,t,R,U) ∧
    Rc_family0_d(X,R,E,κ,t,F) ∧ Rp_model0_d(E,X,U,R,a,F,p,B,T) ∧ Fn0_d(X,B,j) ∧
    ∀ x ∈ X, ∀ y ∈ B, rd_entry0_sat_l(x,y,j) ↔
      ∃ f ∈ F, Rs_const_d(E,x,f) ∧ rd_entry0_sat_l(f,y,p)⟫

theorem il_rel_data0_delta_l {n} (X R κ H E t A U a F p B T j : Term n) :
    (il_rel_data0_m X R κ H E t A U a F p B T j).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.conj (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) ?_)
  refine .conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))) ?_
  refine .conj (rt_traces0_delta_l ..) (.conj (rul0_delta_l ..) (.conj (rt_traces0_delta_l ..) ?_))
  refine .conj (rc_family0_delta_l ..) (.conj (rp_model0_delta_l ..) (.conj (fn0_delta_l ..) ?_))
  exact .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.existsMem _
    (.conj (.forallMem _ (rd_entry0_delta_l ..)) (rd_entry0_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 有界商数据与原初等箭头一起精确恢复原档案。 -/
theorem il_rel_data0_iff_l {ω c X R κ H E t A U a F p B T j : M.Domain}
    (src : Smdl_d I c X R) (ext : Extensional (smdl_structure_l I (R := R) src.2.1)) :
    Il_rel_data0_d kp X R κ H E t A U a F p B T j ∧ Smap_d I ω c a X B j ↔
      Il_rel_ultra_d I ω c X R κ H E t A U a F p B T j := by
  constructor
  · rintro ⟨⟨ft,dom,onto,sets,measure,trace,family,model,fj,rows⟩,elem⟩
    have bnd s x (sx : Rd_entry_d s x t) := dom s (ft.bound_l sx).1 x (ft.bound_l sx).2 sx
    have orig := (rp_model0_iff_l kp).mp model
    refine_pack ⟨ft,bnd,fun x xκ => (onto x (src.2.2.2 x κ xκ).1 xκ).imp fun _ h => h.2,
      (rt_traces0_iff_l Z ft).mp sets,rul0_iff_l.mp measure,(rt_traces0_iff_l Z ft).mp trace,
      (rc_family0_iff_l Z src.2.1 ext ft bnd).mp family,orig,elem,fun x y => ⟨?_,?_⟩⟩
    · intro xy
      have h := fj.bound_l xy
      exact ⟨h.1,(rows x h.1 y h.2).mp xy⟩
    · rintro ⟨hx,f,hf,cn,fy⟩
      exact (rows x hx y (orig.map.projection.output_mem_of_pairMember fy)).mpr ⟨f,hf,cn,fy⟩
  · rintro ⟨ft,dom,onto,sets,measure,trace,family,model,elem,rows⟩
    refine ⟨⟨ft,fun s _ x _ => dom s x,fun x _ h => (onto x h).imp fun s sx => ⟨(ft.bound_l sx).1,sx⟩,
      (rt_traces0_iff_l Z ft).mpr sets,rul0_iff_l.mpr measure,(rt_traces0_iff_l Z ft).mpr trace,
      (rc_family0_iff_l Z src.2.1 ext ft dom).mpr family,(rp_model0_iff_l kp).mpr model,
      fn0_of_function_l kp elem.1.1,fun x hx y _ => (rows x y).trans (and_iff_right hx)⟩,elem⟩

/-- 原后继的商载体是可数代表族的实际满射像。 -/
theorem Il_rel_data0_d.countable_l {ω X R κ H E t A U a F p B T j : M.Domain}
    (hw : M.IsOmega ω) (sizeX : M.CardinalLessOrEqual I X ω)
    (data : Il_rel_data0_d kp X R κ H E t A U a F p B T j) : M.CardinalLessOrEqual I B ω := by
  obtain_dep ⟨ft,_,_,_,_,_,family,model,_,_⟩ := data
  have sizeF := rc_family0_countable_l Z hw sizeX ft family
  have ht := (rp_model0_iff_l kp).mp model
  exact ZF.ordinal_image_bound_l I Z (hw.isOrdinal kp) sizeF ht.map.projection
    (fun b hb => ((ht.map.range b).mp hb).imp fun _ e => ⟨ht.map.projection.input_mem_of_pairMember e,e⟩)

section
omit Z

variable (hKP : M.Models KP) in
set_predicate Il_succ0_d / il_succ0_m (ω L C X R κ J H a₀ B₀ T₀ j₀ u:12 v:8) in M using hKP, hKP.1 :=
  ⟪Il_pos_generic_d(X,R,κ,J,u[0] ,H) ∧
    Il_rel_data0_d(X,R,κ,H,u[1] ,u[2] ,u[3] ,u[4] ,u[5] ,u[6] ,u[7] ,u[8] ,u[9] ,u[10]) ∧
    Smdl0_d(a₀,B₀,T₀) ∧
    Sft_arrow_d(ω,L,C,X,R,u[8] ,u[9] ,u[10] ,v[0] ,v[1] ,v[2] ,v[3]) ∧
    Sft_arrow_d(ω,L,C,u[8] ,u[9] ,B₀,T₀,u[11] ,v[4] ,v[5] ,v[6] ,v[7]) ∧
    (∀ y ∈ B₀, ∃ x ∈ u[8] , rd_entry0_sat_l(x,y,u[11])) ∧
    Cp0_d(X,u[8] ,B₀,u[10] ,u[11] ,j₀)⟫

theorem il_succ0_delta_l {n} (ω L C X R κ J H a₀ B₀ T₀ j₀ : Term n)
    (u : Fin 12 → Term n) (v : Fin 8 → Term n) :
    (il_succ0_m ω L C X R κ J H a₀ B₀ T₀ j₀ u v).IsDelta0 :=
  .conj (il_pos_generic_delta_l ..) (.conj (il_rel_data0_delta_l ..)
    (.conj (smdl0_delta_l ..) (.conj (sft_arrow_delta_l ..) (.conj (sft_arrow_delta_l ..)
      (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (cp0_delta_l ..))))))

private theorem il_comp0_read_l {X B Y j i k : M.Domain} (j₀ : Fn0_d X B j) (i₀ : Fn0_d B Y i)
    (h : Cp0_d X B Y j i k) : It_comp_d j i k := by
  refine ⟨fun p hp => ?_,fun x z => ⟨?_,?_⟩⟩
  · obtain_dep ⟨a,_,b,_,pair⟩ := h.1.1 p hp
    exact ⟨a,b,pair⟩
  · intro xz
    obtain_dep ⟨y,_,xy⟩ := j₀.2.1 x (h.1.bound_l xz).1
    exact ⟨y,xy,(h.value_l j₀ i₀ xy).mp xz⟩
  · rintro ⟨y,xy,yz⟩
    exact (h.value_l j₀ i₀ xy).mpr yz

end

omit Z in
/-- 两张全函数图的复合可在给定的定义域和目标上作有界检验。 -/
theorem il_comp0_iff_l (k : M.Models KP) {X B Y j i s : M.Domain} (hj : Fn0_d X B j) (hi : Fn0_d B Y i) :
    Cp0_d X B Y j i s ↔ It_comp_d j i s := by
  refine ⟨il_comp0_read_l hj hi,fun h => ?_⟩
  obtain_dep ⟨t,ct⟩ := cp0_exists_l k hj hi
  exact (It_comp_d.unique_l k.1 (il_comp0_read_l hj hi ct) h) ▸ ct

/-- 给已经选定的实际后继档案添加全公式检验，两份箭头的表均实际构造。 -/
theorem il_succ0_archive_l {ω L C P c X R κ J H a₀ B₀ T₀ j₀ : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (ext : Extensional (smdl_structure_l I (R := R) src.2.1))
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) (sizeX : M.CardinalLessOrEqual I X ω)
    {u : Fin 12 → M.Domain}
    (gen : Il_pos_generic_d X R κ J (u 0) H)
    (power : Il_rel_ultra_d I ω c X R κ H (u 1) (u 2) (u 3) (u 4) (u 5) (u 6)
      (u 7) (u 8) (u 9) (u 10))
    (target : Smdl_d I a₀ B₀ T₀) (bij : M.IsSetBijectionFromTo I (u 11) (u 8) B₀)
    (rename : Smap_d I ω (u 5) a₀ (u 8) B₀ (u 11)) (comp : It_comp_d (u 10) (u 11) j₀) :
    ∃ v : Fin 8 → M.Domain, (∀ i, M.CardinalLessOrEqual I (v i) ω) ∧
      Il_succ0_d kp ω L C X R κ J H a₀ B₀ T₀ j₀ u v := by
  obtain_dep ⟨data,map⟩ := (il_rel_data0_iff_l Z src ext).mpr power
  have ht : Rp_model_d I (u 1) X (u 4) R (u 5) (u 6) (u 7) (u 8) (u 9) := by
    obtain_dep ⟨_,_,_,_,_,_,_,model,_,_⟩ := data
    exact (rp_model0_iff_l kp).mp model
  have sizeB := data.countable_l Z hw sizeX
  have sizeY := ZF.ordinal_image_bound_l I Z (hw.isOrdinal kp) sizeB bij.1.1 bij.2
  obtain_dep ⟨J₁,K₁,T₁,U₁,j₁,k₁,t₁,u₁,chart⟩ := (smap_chart_iff_l Z hw prod ops codes src ht.code sizeX sizeB).mp map
  obtain_dep ⟨J₂,K₂,T₂,U₂,j₂,k₂,t₂,u₂,copy⟩ := (smap_chart_iff_l Z hw prod ops codes ht.code target sizeB sizeY).mp rename
  have fj := fn0_of_function_l kp map.1.1
  have fν := fn0_of_function_l kp bij.1.1
  let v : Fin 8 → M.Domain := fun i => [J₁,K₁,T₁,U₁,J₂,K₂,T₂,U₂].get i
  refine ⟨v,fun i => ?_,⟨gen,data,(smdl0_iff_l kp).mpr target,chart,copy,bij.2,(il_comp0_iff_l kp fj fν).mpr comp⟩⟩
  exact Fin.cases j₁ (Fin.cases k₁ (Fin.cases t₁ (Fin.cases u₁
    (Fin.cases j₂ (Fin.cases k₂ (Fin.cases t₂ (Fin.cases u₂ (fun i => Fin.elim0 i)))))))) i

theorem Il_succ0_d.read_l {ω L C P c X R κ J H a₀ B₀ T₀ j₀ : M.Domain}
    {u : Fin 12 → M.Domain} {v : Fin 8 → M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (ext : Extensional (smdl_structure_l I (R := R) src.2.1))
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (h : Il_succ0_d kp ω L C X R κ J H a₀ B₀ T₀ j₀ u v) : Il_succ_d I ω c X R κ J H a₀ B₀ T₀ j₀ := by
  obtain_dep ⟨gen,data,h₀,chart,copy,onto,comp⟩ := h
  have md : Smdl_d I (u 5) (u 8) (u 9) := by
    obtain_dep ⟨_,_,_,_,_,_,_,model,_,_⟩ := data
    exact ((rp_model0_iff_l kp).mp model).code
  have target := (smdl0_iff_l kp).mp h₀
  have map := chart.read_l Z hw prod ops codes src md
  have next := copy.read_l Z hw prod ops codes md target
  have orig := (il_rel_data0_iff_l Z src ext).mp ⟨data,map⟩
  exact_pack ⟨u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,u 10,u 11,gen,orig,target,⟨next.1,onto⟩,next,
    (il_comp0_iff_l kp (fn0_of_function_l kp map.1.1) (fn0_of_function_l kp next.1.1)).mp comp⟩

/-- 有界检验精确给出原后继，包括实际换码及指定复合图。 -/
theorem il_succ0_iff_l {ω L C P c X R κ J H a₀ B₀ T₀ j₀ : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (ext : Extensional (smdl_structure_l I (R := R) src.2.1))
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) (sizeX : M.CardinalLessOrEqual I X ω) :
    Il_succ_d I ω c X R κ J H a₀ B₀ T₀ j₀ ↔
      ∃ (u : Fin 12 → M.Domain) (v : Fin 8 → M.Domain),
        (∀ i, M.CardinalLessOrEqual I (v i) ω) ∧
        Il_succ0_d kp ω L C X R κ J H a₀ B₀ T₀ j₀ u v := by
  constructor
  · rintro ⟨q,E,t,A,U,a,F,p,B,T,j,ν,gen,power,target,bij,rename,comp⟩
    let u : Fin 12 → M.Domain := fun i => [q,E,t,A,U,a,F,p,B,T,j,ν].get i
    exact ⟨u,il_succ0_archive_l Z hw src ext prod ops codes sizeX
      gen power target bij rename comp⟩
  · rintro ⟨u,v,_,h⟩
    exact h.read_l Z hw src ext prod ops codes

end YesMetaZFC.SetTheory.Pmax
