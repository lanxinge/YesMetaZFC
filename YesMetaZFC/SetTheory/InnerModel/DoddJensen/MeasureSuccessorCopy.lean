import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasurePullback
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 单测度的后继复制

源超幂的代表函数沿原图送往目标，再取目标中的商类。逐点隶属的大集由有界式
搬运，因此沿这张实际函数图可把目标超幂的良基性回拉到源超幂。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
private set_predicate Dj_rep_mem_d / dj_rep_mem_m (A W F G) in M using e :=
  ⟪∀ i ∈ A, ∃ x ∈ W, ∃ y ∈ W,
    rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(i,y,G) ∧ x ∈ y⟫

variable (e : Extensional M) in
private set_predicate Dj_rep_edge_d / dj_rep_edge_m (p T f g) in M using e :=
  ⟪∃ X Y, rd_entry0_sat_l(f,X,p) ∧ rd_entry0_sat_l(g,Y,p) ∧ rd_entry0_sat_l(X,Y,T)⟫

/-- 代表函数的定义域和实际值域界可沿有界初等图一起搬运。 -/
theorem Dj_raw_d.copy_rep_l (Z : M.Models ZF)
    {d Y B r₀ c₀ G₀ p₀ C₀ T₀ D X U r c G p C T A P a e V e' S j F F' : M.Domain}
    (raw₀ : Dj_raw_d d Y B r₀ c₀ G₀ p₀ C₀ T₀) (raw : Dj_raw_d D X U r c G p C T)
    (hy : Ja_value_d B a Y) (tx : M.TransitiveSet X)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y P V)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) e' X A S)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e V e' S j sy.1 sx.1)
    (dd : Rd_entry_d d D j) (fG : M.mem F G₀) (ff : Rd_entry_d F F' j) : M.mem F' G := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨W,wY,tw,fW⟩ := ja_transitive_enclosure_l Z hy ((raw₀.2.2.1 F).mp fG).1
  obtain_dep ⟨W',w'X,ww⟩ := g.inject.1.2.2 W wY
  have hfn := ((raw₀.2.2.1 F).mp fG).2.retarget_l (fun i y iy => (rd_entry_transitive_l tw fW iy).2)
  let η (d W F : M.Domain) : Env M 3 := ⟨fun i => [d,W,F].get i,fun _ => d⟩
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have read d W F : Formula.satisfies (η d W F) φ ↔ Fn0_d d W F := fn0_sat_l k.1 ..
  have test := g.base_l I k sy sx (ja_value_trans_l (ZF.models_kpi_l Z) hy) tx (p := φ)
    (fn0_delta_l ..) (fn0_m_freeClosed _ _ _ rfl rfl rfl)
    (η d W F) (η D W' F') (Fin.cases dd (Fin.cases ww (Fin.cases ff (fun i => i.elim0))))
  have fn' := (read D W' F').mp (test.mp ((read d W F).mpr hfn))
  exact (raw.2.2.1 F').mpr ⟨g.inject.1.output_mem_of_pairMember ff,fn'.mono_target_l (tx W' w'X)⟩

/-- 在实际代表族上复制逐点隶属；由目标商的良基性推出源商良基。 -/
theorem Dj_raw_d.pullback_wf_l (Z : M.Models ZF)
    {d Y B r₀ c₀ G₀ p₀ C₀ T₀ D X U r c G p C T A a e V d' S j : M.Domain}
    (raw₀ : Dj_raw_d d Y B r₀ c₀ G₀ p₀ C₀ T₀) (raw : Dj_raw_d D X U r c G p C T)
    (oa : M.IsOrdinal a) (hy : Ja_value_d B a Y) (tx : M.TransitiveSet X)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y B V)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U d' A S)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e V d' S j sy.1 sx.2.1)
    (dd : Rd_entry_d d D j) (wf : Wf_rel_d C T) : Wf_rel_d C₀ T₀ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have ty := ja_value_trans_l K hy
  have cl := (ja_value_closed_l K oa hy).1
  have m₀ := (rp_model0_iff_l k).mp raw₀.2.2.2
  have m := (rp_model0_iff_l k).mp raw.2.2.2
  obtain_dep ⟨J,jJ⟩ := ZF.exists_restriction Z I j G₀
  have fn := jJ.isSetFunctionFromTo g.inject.1 (fun F h => ((raw₀.2.2.1 F).mp h).1)
  have fn' : M.IsSetFunctionFromTo I J G₀ G := ⟨fn.1,fn.2.1,fun F hF =>
    (fn.2.2 F hF).imp fun F' h => ⟨raw₀.copy_rep_l Z raw hy tx sy sx.2 g dd hF ((jJ.2 F F').mp h.2).2,h.2⟩⟩
  obtain_dep ⟨q,hq,hqp⟩ := ZF.exists_compositionFunction Z I fn' m.map.projection
  -- 在代表族上读出源商的隶属，直接把每个代表送到目标商。
  let ψ : BinarySchema 2 := {code := closedₛ dj_rep_edge_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let θ : Env M 2 := ⟨Fin.cases p₀ (fun _ => T₀),fun _ => p₀⟩
  obtain_dep ⟨P,_,hP⟩ := ZF.exists_setRelationOn_of_denote Z I ψ θ G₀
  have edges f h : Rd_entry_d f h P ↔ M.mem f G₀ ∧ M.mem h G₀ ∧ Dj_rep_edge_d p₀ T₀ f h := by
    have read : ψ.denote θ f h ↔ Dj_rep_edge_d p₀ T₀ f h := by
      simp only [ψ,schema_read,dj_rep_edge_sat_l k.1]
      rfl
    exact (hP f h).trans (and_congr_right fun _ => and_congr_right fun _ => read)
  refine (wf_quotient_l Z (P := P) (fn0_of_function_l k m₀.map.projection)
    (fun a ha => (m₀.map.range a).mp ha) ?_).mpr (wf_of_map_l Z wf (fn0_of_function_l k hq) ?_)
  · intro F G u v fu gv
    refine ⟨fun uv => (edges F G).mpr ⟨m₀.map.projection.input_mem_of_pairMember fu,
      m₀.map.projection.input_mem_of_pairMember gv,u,v,fu,gv,uv⟩,?_⟩
    rintro e
    obtain_dep ⟨x,y,fx,gy,xy⟩ := ((edges F G).mp e).2.2
    exact m₀.map.projection.1.2 F x u fx fu ▸ m₀.map.projection.1.2 G y v gy gv ▸ xy
  · intro F₀ F₁ u v edge fu gv
    obtain_dep ⟨fG,gG,u₀,v₀,fq,gq,uv⟩ := (edges F₀ F₁).mp edge
    obtain_dep ⟨_,F,fj,hf⟩ := (hqp F₀ u).mp fu
    obtain_dep ⟨_,H,gj,hg⟩ := (hqp F₁ v).mp gv
    have ff := ((jJ.2 F₀ F).mp fj).2
    have gg := ((jJ.2 F₁ H).mp gj).2
    obtain_dep ⟨A₀,aB,large⟩ := (m₀.relation F₀ F₁ u₀ v₀ fq gq).mp uv
    obtain_dep ⟨A',_,aa⟩ := g.inject.1.2.2 A₀ (sy.2.1 A₀ aB)
    have aU := (sx.1.1 A' ((g.pred_l k sy sx.2 aa).mp aB)).2
    have fY := ((raw₀.2.2.1 F₀).mp fG).1
    have gY := ((raw₀.2.2.1 F₁).mp gG).1
    obtain_dep ⟨E,eY,hE⟩ := cl.exists_l k .pair fY gY fY
    obtain_dep ⟨W,wY,tw,eW⟩ := ja_transitive_enclosure_l Z hy eY
    have fW := tw E eW F₀ ((hE F₀).mpr (.inl rfl))
    have gW := tw E eW F₁ ((hE F₁).mpr (.inr rfl))
    have mem : Dj_rep_mem_d A₀ W F₀ F₁ := by
      intro i hi
      obtain_dep ⟨x,_,y,_,fx,gy,xy⟩ := large i hi
      exact ⟨x,(rd_entry_transitive_l tw fW fx).2,y,(rd_entry_transitive_l tw gW gy).2,fx,gy,((raw₀.2.1 x y).mp xy).2.2⟩
    obtain_dep ⟨W',w'X,ww⟩ := g.inject.1.2.2 W wY
    let η (A W F H : M.Domain) : Env M 4 := ⟨fun i => [A,W,F,H].get i,fun _ => A⟩
    let φ := dj_rep_mem_m (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)
    have test := g.base_l I k sy sx.2 ty tx (p := φ) (.forallMem _ (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))))
      (dj_rep_mem_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (η A₀ W F₀ F₁) (η A' W' F H)
      (Fin.cases aa (Fin.cases ww (Fin.cases ff (Fin.cases gg (fun i => i.elim0)))))
    have tr : Dj_rep_mem_d A' W' F H :=
      (dj_rep_mem_sat_l k.1 (η A' W' F H) ..).mp (test.mp ((dj_rep_mem_sat_l k.1 (η A₀ W F₀ F₁) ..).mpr mem))
    refine (m.relation F H u v hf hg).mpr ⟨A',aU,?_⟩
    intro i hi
    obtain_dep ⟨x,xw,y,yw,fx,hy,xy⟩ := tr i hi
    have xX := tx W' w'X x xw
    have yX := tx W' w'X y yw
    exact ⟨x,xX,y,yX,fx,hy,(raw.2.1 x y).mpr ⟨xX,yX,xy⟩⟩

/-- 若目标有实际的规范后继，源单测度层也有良基的规范后继。 -/
theorem Dj_stage_d.pullback_successor_l (Z : M.Models ZF)
    {d Y B e V D X U c A R j D' X' U' i : M.Domain}
    (h₀ : Dj_stage_d d Y B) (h : Dj_stage_d D X U) (next : Dj_succ_d D X U D' X' U' i)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y B V)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e V c R j sy.1 sx.2.1) (dd : Rd_entry_d d D j) :
    ∃ δ W P l, Dj_succ_d d Y B δ W P l ∧ Dj_stage_d δ W P := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a,oa,hY⟩ := h₀.level
  obtain_dep ⟨_,_,hX⟩ := h.level
  obtain_dep ⟨_,_,_,_,_,_,_,raw,iso,_,_,_,_⟩ := next
  obtain_dep ⟨_,_,_,_,_,_,raw₀⟩ := dj_ultrapower_l Z oa hY h₀.index h₀.ultra.base
  have wf := raw₀.pullback_wf_l Z raw oa hY (ja_value_trans_l K hX) sy sx g dd (iso.well_founded_l k)
  obtain_dep ⟨δ,W,P,l,succ,stage,_⟩ := dj_succ_of_wf_l Z h₀ raw₀ wf
  exact ⟨δ,W,P,l,succ,stage⟩

end YesMetaZFC.SetTheory.InnerModel
