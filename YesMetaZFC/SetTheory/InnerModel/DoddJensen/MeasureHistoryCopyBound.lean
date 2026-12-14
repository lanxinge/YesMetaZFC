import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCopyBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopySyntax
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCritical

/-! # 传递值域界沿整个复制历史保持

后继使用代表函数的值域。极限的每条复制边都来自较早一条边的两侧投影，
因而把较早的界和原像一同投影即可。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Dj_bounded_at_d / dj_bounded_at_m (G J z T i) in M using ext :=
  ⟪∀ f A q, It_map_d(G,z,i,f) → rd_entry0_sat_l(T,A,f) → rd_entry0_sat_l(i,q,J) →
    ∀ x y, rd_entry0_sat_l(x,y,q) → y ∈ A⟫

/-- 根节点的传递集合沿任一中间阶段分解，分解出的值仍是传递集合。 -/
theoremₛ Dj_history_d.factor_l (Z : M.Models ZF) {D X U α L Q G K V z T i j f g A}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (hz : M.mem z α) (zero : ∀ x, ¬ M.mem x z) (tX : M.mem T X) (tr : M.TransitiveSet T)
    (ij : It_map_d G i j g) (zj : It_map_d G z j f) (TA : Rd_entry_d T A f) :
    ∃ p C, It_map_d G z i p ∧ Rd_entry_d T C p ∧ M.TransitiveSet C ∧ Rd_entry_d C A g := by
  let k := ZF.modelsKP Z
  let Kp := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let o := h.diagram.order.ordinal
  obtain_dep ⟨d,Y',W,c,R,s⟩ := h.at_l hz
  obtain ⟨rfl,rfl,rfl⟩ := h.root z d Y' W c R zero s
  obtain_dep ⟨st,B,src⟩ := h.stages z d Y' W c R s
  obtain_dep ⟨_,_,hX⟩ := st.level
  obtain ⟨hi,hj⟩ := h.diagram.order.bound i j (h.diagram.map_bound_l ij)
  have zi : z = i ∨ M.mem z i := (o.compare_eq_l Z.1 hz hi).elim Or.inl
    (fun t => t.elim Or.inr (fun iz => (zero i iz).elim))
  obtain_dep ⟨p,zp⟩ := h.map_l hz hi zi
  obtain_dep ⟨a,Yᵢ,Wᵢ,d,S,si⟩ := h.at_l hi
  obtain_dep ⟨b,Yⱼ,Wⱼ,e,R',sj⟩ := h.at_l hj
  obtain_dep ⟨C,cY,TC⟩ := (h.arrow_function_l zp s si).2.2 T tX
  obtain_dep ⟨A',_,CA⟩ := (h.arrow_function_l ij si sj).2.2 C cY
  have eq := (h.arrow_function_l zj s sj).1.2 T A' A (h.diagram.comp z i j p g f zp ij zj T C A' TC CA) TA
  obtain_dep ⟨stᵢ,Bᵢ,dst⟩ := h.stages i a Yᵢ Wᵢ d S si
  obtain_dep ⟨_,_,hY⟩ := stᵢ.level
  have ff := (h.elementary_l Z).arrows z i p c Y' B R d Yᵢ Bᵢ S zp s.2.2.1 si.2.2.1 src.2 dst.2
  have tc := ((ff.s0_l I).transitive_l I k src.2 dst.2 (ja_value_trans_l Kp hX) (ja_value_trans_l Kp hY) TC).mp tr
  exact ⟨p,C,zp,TC,tc,eq ▸ CA⟩

theoremₛ Dj_copy_record_d.range_bounded_l (Z)
    {D₀ Y U₀ D X U α L₀ Q₀ G₀ K₀ V₀ L Q G K V init J z T}
    (h₀ : Dj_history_d (ZF.modelsKP Z) D₀ Y U₀ α L₀ Q₀ G₀ K₀ V₀)
    (h)
    (rec : Dj_copy_record_d (ZF.modelsKP Z) α Q₀ G₀ K₀ V₀ Q G K V init J)
    (hz zero tX tr)
    (bound : ∀ x y, Rd_entry_d x y init → M.mem y T) :
    ∀ i f A q, It_map_d G z i f → Rd_entry_d T A f → Rd_entry_d i q J →
      ∀ x y, Rd_entry_d x y q → M.mem y A := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let o := h.diagram.order.ordinal
  have sd := (dj_copy_check_iff_l Z h₀ h).mp rec.1
  let φ : UnarySchema 4 := { code := closedₛ dj_bounded_at_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  let ρ : Env M 4 := ⟨fun i => [G,J,z,T].get i,fun _ => T⟩
  have sat i : φ.denote ρ i ↔ Dj_bounded_at_d G J z T i := readₛ dj_bounded_at_sat_l Z.1 ..
  intro i
  apply (sat i).mp (ZF.mem_ind_l M Z I φ ρ ?_ i)
  intro j ih
  apply (sat j).mpr
  intro f A q zf TA jq x y xy
  have hj := (sd.domain j).mpr ⟨q,jq⟩
  rcases js_ordinal_cases_l Z.1 (o.mem hj) with emp | ⟨i,ij,sc⟩ | lim
  · have e := Z.1.eq_of_same_members z j (fun x => iff_of_false (zero x) (emp x))
    subst j
    have b := rec.2.1 z q jq zero
    have a := h.diagram.identity z f zf T A TA
    exact a ▸ bound x y (b ▸ xy)
  · obtain_dep ⟨p,ip⟩ := (sd.domain i).mp (o.transitive j hj i ij)
    obtain_dep ⟨d,A₀,B₀,c₀,R₀,d',X₁,U₁,c₁,R₁,A₁,Y₁,si,ti,_,⟨c₂,R₂,jc₂,sm⟩,next⟩ :=
      rec.2.2.1 i j p q ip jq sc
    obtain_dep ⟨b,W,_,tj,_,_⟩ := h.measured_l jc₂ ((smdl0_iff_l k).mp sm)
    obtain_dep ⟨g,ig,succ⟩ := h.successor i j d' X₁ U₁ c₁ R₁ b Y₁ W c₂ R₂ sc ti tj
    obtain_dep ⟨u,C,zu,TC,trC,CA⟩ := h.factor_l Z hz zero tX tr ig zf TA
    obtain_dep ⟨s₀,P₀,src₀⟩ := h₀.stages i d A₀ B₀ c₀ R₀ si
    obtain_dep ⟨s₁,P₁,src₁⟩ := h.stages i d' X₁ U₁ c₁ R₁ ti
    have p₀ := sd.stages i p c₀ A₀ P₀ R₀ c₁ X₁ P₁ R₁ ip si.2.2.1 ti.2.2.1 src₀.2 src₁.2
    have crit := sd.critical i p d d' ip si.1 ti.1
    balance [next.range_bounded_l, ((sat i).mp (ih i ij) u C p zu TC ip)]
  · obtain_dep ⟨J',P₀,P,res,_,legs,map⟩ := rec.2.2.2 j q jq lim
    obtain_dep ⟨i,p,_,g,u,v,ip,_,ig,uv,_,vy⟩ := (map.2 x y).mp xy
    have ⟨ij,ip'⟩ := (res.2 i p).mp ip
    have ijg := ((legs.2 i g).mp ig).2
    obtain_dep ⟨f',C,zf',TC,_,CA⟩ := h.factor_l Z hz zero tX tr ijg zf TA
    balance [Iff.mp, h.mem_iff_l, ((sat i).mp (ih i ij) f' C p zf' TC ip' u v uv)]

end YesMetaZFC.SetTheory.InnerModel
