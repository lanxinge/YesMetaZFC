import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActivePoint

/-! # 读回失败时，新点上的值不回归

读回成功时，等值纤维与尾集的交直接给出判定集。若没有成功值，
但函数在正集上回归，正规性给出一条正的常值纤维，与失败矛盾。
这里的全函数图和等值纤维均实际构造在含 W 的鼠层中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {θ T V W F G x : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (st : Dj_stage_d θ T V) (wt : M.mem W T) (ft : M.mem F T) (fn : Fn0_d W W F)
  (cl : Rd_closed_d W) (tw : M.MemberSubset θ W)
include Z st wt ft fn cl tw

private theoremₛ dj_future_values_l (xw : M.mem x W) :
    ∃ f, M.mem f T ∧ Fn0_d θ W f ∧
      ∀ z, M.mem z θ → ∀ y, Rd_entry_d z y f ↔ Ra_section_d W F x z y := by
  obtain_dep ⟨a,oa,lev⟩ := st.level
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ra_section_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1)
    delta0 := deltaₛ ra_section_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases F (fun _ => x)),fun _ => x⟩
  have sat i y : φ.denote ρ y i ↔ Ra_section_d W F x i y := readₛ ra_section_sat_l Z.1 ..
  have xt := ja_value_trans_l K lev W wt x xw
  obtain_dep ⟨f,t,ff,read⟩ := ja_uniform_l Z oa lev st.index wt φ ρ (Fin.cases wt (Fin.cases ft (fun _ => xt))) (by
    intro z zt
    obtain_dep ⟨p,pw,tag⟩ := cl.pair_l k xw (tw z zt)
    obtain_dep ⟨y,yw,py⟩ := fn.2.1 p pw
    exact ⟨y,yw,(sat z y).mpr ⟨p,pw,tag,py⟩⟩)
  refine ⟨f,t,ff,fun z zt y => ⟨fun zy => (sat z y).mp (read z y zy),?_⟩⟩
  intro val
  obtain_dep ⟨w,_,zw⟩ := ff.2.1 z zt
  obtain_dep ⟨_,_,tag,edge⟩ := (sat z w).mp (read z w zw)
  exact ((Ra_section_d.read_l k fn tag edge).mp val).symm ▸ zw

private theoremₛ dj_unreturned_l (xw : M.mem x W) (fail : ¬ ∃ y, Ra_return_d θ V W F x y) :
    ∃ C, M.mem C V ∧ ∀ z, M.mem z C → ∀ w, Ra_section_d W F x z w → ¬ M.mem w z := by
  obtain_dep ⟨f,ft',ff,row⟩ := dj_future_values_l Z st wt ft fn cl tw xw
  obtain_dep ⟨a,oa,lev⟩ := st.level
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.existsMem .newest (rd_entry0_m (.bound 1) .newest (.bound 2))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat z : φ.denote ρ z ↔ ∃ y, M.mem y z ∧ Rd_entry_d z y f := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨A,at',read⟩ := ja_separation_l Z oa lev st.index φ ρ (fun _ => ft')
  have sub z za := ((read z).mp za).1
  obtain_dep ⟨C,ct,diff⟩ := (ja_value_closed_l K oa lev).1.exists_l k .diff st.index at' st.index
  rcases st.ultra.decides A C at' sub ct diff with av | cv
  · have reg z w (za : M.mem z A) (zw : Rd_entry_d z w f) : M.mem w z := by
      obtain_dep ⟨y,yz,zy⟩ := (sat z).mp ((read z).mp za).2
      exact (fn0_function_l k ff).1.2 z y w zy zw ▸ yz
    have tr := ja_value_trans_l K lev
    obtain_dep ⟨y,D,yt,dv,all⟩ := st.normal A f av ft' (ff.mono_target_l (tr W wt)) reg
    obtain_dep ⟨H,ht,fiber⟩ := (ja_value_closed_l K oa lev).1.exists_l k .fiber ft' (tr θ st.index y yt) ft'
    have hv := st.ultra.upward D H dv ht (fun z zh => (ff.bound_l ((fiber z).mp zh)).1)
      (fun z zd => (fiber z).mpr (all z zd))
    refine (fail ⟨y,yt,H,hv,fun z => (fiber z).trans ?_⟩).elim
    exact ⟨fun zy => ⟨(ff.bound_l zy).1,(row z (ff.bound_l zy).1 y).mp zy⟩,
      fun h => (row z h.1 y).mpr h.2⟩
  · refine ⟨C,cv,?_⟩
    intro z zc w val wz
    obtain ⟨zt,za⟩ := (diff z).mp zc
    exact za ((read z).mpr ⟨zt,(sat z).mpr ⟨w,wz,(row z zt w).mpr val⟩⟩)

theoremₛ Ra_rgraph_d.sample_l (h : Ra_rgraph_d θ V W F G) : Dj_sampled_d true V W F G := by
  intro x xw
  by_cases ok : ∃ y, Ra_return_d θ V W F x y
  · obtain_dep ⟨y,ret⟩ := ok
    obtain_dep ⟨yt,A,av,read⟩ := ret
    obtain_dep ⟨B,bv,tail⟩ := st.tails y yt
    obtain_dep ⟨C,cv,ca,cb⟩ := st.ultra.base.meet A B av bv
    have meet D E (dv : M.mem D V) (ev : M.mem E V) : ∃ z, M.mem z D ∧ M.mem z E := by
      obtain_dep ⟨L,lv,ld,le⟩ := st.ultra.base.meet D E dv ev
      obtain_dep ⟨i,il⟩ := st.ultra.proper L lv
      exact ⟨i,ld i il,le i il⟩
    refine ⟨C,cv,?_⟩
    rintro z zc w u ⟨_,_,tag,edge⟩ xu
    obtain rfl := (Ra_section_d.read_l k fn tag edge).mp ((read z).mp (ca z zc)).2
    refine .inl ⟨tail z (cb z zc),?_⟩
    have ans : Ra_answer_d W u (Ra_return_d θ V W F x) := h.2 x u xu
    have one := ans.success_l (fun _ _ _ _ => Ra_return_d.unique_l k meet fn) (tw _ yt) ⟨yt,A,av,read⟩
    exact fun t => (one t).trans ⟨Or.inl,fun e => e.elim id id⟩
  · obtain_dep ⟨C,cv,no⟩ := dj_unreturned_l Z st wt ft fn cl tw xw ok
    exact ⟨C,cv,fun z zc w u val xu => .inr ⟨no z zc w val,fun y yu =>
      ok ⟨y,((h.2 x u xu y).mp yu).2⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
