import YesMetaZFC.SetTheory.Stationary.CountableStageImage
import YesMetaZFC.SetTheory.Stationary.CountableCarrierFamily
import YesMetaZFC.Model.SetTheory.DirectedSystem.Overview

/-! # 扩张内低塔代表像系统的实际定向极限

先把真实地面载体列逐项送入同一个上方有界商，再按包含形成实际分量系统。
标号、过渡图、成员关系、商投影与极限全部在扩张内部构造；其良基性由已构造的
上方坍塌回拉，不把可数定向性或低塔极限良基性当作输入。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

theorem fe_stage_family_l (hE : E.Models ZF) {A C q J D F : E.Domain}
    (quot : Fn0_d A C q) (fn : Fn0_d J D F) (V : E.Domain) :
    ∃ B T, E.IsPowerSetOf B C ∧ Fn0_d J B T ∧ ∀ i X, Rd_entry_d i X T ↔
      ∃ Q, Rd_entry_d i Q F ∧ Fe_stage_d V A q Q X := by
  let I := kp_pair_l (ZF.modelsKP hE)
  obtain_dep ⟨B,power⟩ := ZF.exists_powerSet hE C
  let φ : BinarySchema 4 := { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 6))
    (fe_stage_m (.bound 3) (.bound 4) (.bound 5) .newest (.bound 1))) }
  let ρ : Env E 4 := ⟨fun i => [V,A,q,F].get i,fun _ => V⟩
  have read i X : φ.denote ρ i X ↔ ∃ Q, Rd_entry_d i Q F ∧ Fe_stage_d V A q Q X := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l hE.1,fe_stage_sat_l hE.1]; rfl
  obtain_dep ⟨T,table,graph⟩ := ZF.exists_setFunctionFromTo_of_denote hE I φ ρ (source := J) (target := B) (by
    intro i hi
    obtain_dep ⟨Q,_,edge⟩ := fn.2.1 i hi
    obtain_dep ⟨X,stage⟩ := fe_stage_exists_l hE quot V Q
    exact ⟨X,(read i X).mpr ⟨Q,edge,stage⟩⟩) (by
      intro i _ X Y hx hy
      obtain_dep ⟨Q,edge,stage⟩ := (read i X).mp hx
      obtain_dep ⟨Q',edge',stage'⟩ := (read i Y).mp hy
      obtain rfl := (fn0_function_l (ZF.modelsKP hE) fn).1.2 i Q' Q edge' edge
      exact hE.1.eq_of_same_members X Y (fun x => (stage x).trans (stage' x).symm)) (by
        intro i X _ hx
        obtain_dep ⟨_,_,stage⟩ := (read i X).mp hx
        exact (power X).mpr (stage.subset_l quot))
  refine ⟨B,T,power,fn0_of_function_l (ZF.modelsKP hE) table,fun i X => (graph i X).trans ?_⟩
  rw [read]
  exact ⟨And.right,fun h => ⟨h.elim (fun _ h => (fn.bound_l h.1).1),h⟩⟩

/-- 载体图与每个分量的成员方程均实际给出；最后一式精确识别极限像的并。 -/
theorem ct_stage_limit_l (hZF : M.Models ZF) (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {G : M.Domain → Prop} {ω η L ρ K V : M.Domain} {A q C R U f : E.Domain}
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) η ω L)
    (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) ρ K)
    (bound : ∀ i δ, Rd_entry_d i δ η → M.mem δ ρ)
    (quot : Fe_quotient_d hZF (G := G) e V A q C R) (iso : Wc_iso_d C R U f) :
    ∃ B F D T J O X p H S π N Rₙ k,
      M.IsPowerSetOf B K ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) F ω B ∧
      (∀ i Q, Rd_entry_d i Q F ↔ ∃ δ W, Rd_entry_d i δ η ∧
        V_d (kp_pair_l (ZF.modelsKP hZF)) δ W ∧ Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω W Q) ∧
      E.IsPowerSetOf D C ∧ Fn0_d (e ω) D T ∧
      (∀ i Y, Rd_entry_d i Y T ↔ ∃ Q, Rd_entry_d i Q (e F) ∧ Fe_stage_d (e V) A q Q Y) ∧
      (∀ Y, E.mem Y J ↔ ∃ i, Rd_entry_d i Y T) ∧
      Di_system_d J O X p H S ∧ Di_limit_d X p H S π N Rₙ ∧ Wf_rel_d N Rₙ ∧
      E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hE)) k N C ∧
      (∀ Y Z, Rd_entry_d Y Z O ↔ E.mem Y J ∧ E.mem Z J ∧ E.MemberSubset Y Z) ∧
      (∀ z, E.mem z X ↔ ∃ Y, E.mem Y J ∧ ∃ y, E.mem y Y ∧ KPair_d E z Y y) ∧
      (∀ y, (∃ z, Rd_entry_d z y k) ↔ ∃ Y, E.mem Y J ∧ E.mem y Y) ∧
      (∀ x y B D, Rd_entry_d x B k → Rd_entry_d y D k → (Rd_entry_d x y Rₙ ↔ Rd_entry_d B D R)) ∧
      ∃ l, Fn0_d X C l ∧
        (∀ a i x, Rd_entry_d a i p → Rd_entry_d a x l → KPair_d E a i x) ∧
        (∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a x l → Rd_entry_d b y l →
          (Rd_entry_d a b H ↔ Rd_entry_d i j O ∧ x = y)) ∧
        (∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a x l → Rd_entry_d b y l →
          (Rd_entry_d a b S ↔ i = j ∧ Rd_entry_d x y R)) ∧
        ∀ a B x, Rd_entry_d a B π → Rd_entry_d a x l → Rd_entry_d B x k := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨B,F,power,table,read⟩ := ct_family_exists_l I hZF fn rank bound
  have mapped := (fe_fn_image_l hZF.1 hE.1 e inj full ω B F).mp (fn0_of_function_l (ZF.modelsKP hZF) table)
  obtain_dep ⟨D,T,powerC,tableT,readT⟩ := fe_stage_family_l hE quot.function mapped (e V)
  obtain_dep ⟨J,range⟩ := ZF.exists_range_of_setFunction hE (kp_pair_l (ZF.modelsKP hE))
    (fn0_function_l (ZF.modelsKP hE) tableT).1 (fn0_function_l (ZF.modelsKP hE) tableT).2.1
  have decode Y (hY : E.mem Y J) : ∃ i Q δ W, Rd_entry_d i Q F ∧ Rd_entry_d i δ η ∧ V_d I δ W ∧
      Ct_carrier_d I ω W Q ∧ Fe_stage_d (e V) A q (e Q) Y := by
    obtain_dep ⟨j,edge⟩ := (range Y).mp hY
    obtain_dep ⟨Q,qe,stage⟩ := (readT j Y).mp edge
    obtain_dep ⟨i,Q',edge',_,rfl⟩ := (image_entries_l e full table.1.1 j Q).mp qe
    obtain_dep ⟨δ,W,eδ,low,carrier⟩ := (read i Q').mp edge'
    exact_pack ⟨i,Q',δ,W,edge',eδ,low,carrier,stage⟩
  have sub : ∀ Y, E.mem Y J → E.MemberSubset Y C := by
    intro Y hY
    obtain_dep ⟨_,_,_,_,_,_,_,_,stage⟩ := decode Y hY
    exact stage.subset_l quot.function
  have directed : ∀ Y Z, E.mem Y J → E.mem Z J →
      ∃ W, E.mem W J ∧ E.MemberSubset Y W ∧ E.MemberSubset Z W := by
    intro Y Z hY hZ
    obtain_dep ⟨i,Q,δ,W,_,eδ,rankW,small,sy⟩ := decode Y hY
    obtain_dep ⟨j,Q',ε,W',_,eε,rankW',large,sz⟩ := decode Z hZ
    have imageSub {Q Q' : M.Domain} (sub : M.MemberSubset Q Q') : E.MemberSubset (e Q) (e Q') := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := (full Q x).mp hx
      exact (image_member_l e inj full).mpr (sub a ha)
    have compare (he : M.MemberSubset δ ε) : E.MemberSubset Y Z :=
      sy.mono_l sz (imageSub (small.mono_l I large (ZF.v_mono_l I hZF rankW rankW' he)))
    rcases (v_ordinal_l I rank).wellOrder.linear.compare δ (bound i δ eδ) ε (bound j ε eε) with eq | lt | gt
    · exact ⟨Z,hZ,compare (fun x hx => (eq x).mp hx),fun _ h => h⟩
    · exact ⟨Z,hZ,compare ((v_ordinal_l I rankW').transitive δ lt),fun _ h => h⟩
    · exact ⟨Y,hY,(fun _ h => h),sz.mono_l sy (imageSub
        (large.mono_l I small (ZF.v_mono_l I hZF rankW' rankW ((v_ordinal_l I rankW).transitive ε gt))))⟩
  obtain_dep ⟨O,X,p,H,S,π,N,Rₙ,k,system,_,limit,wf,map,ordered,labelled,onto,l,lf,lp,lt,lr,comm⟩ :=
    di_union_l hE sub directed (iso.well_founded_l (ZF.modelsKP hE))
  obtain_dep ⟨k',embedding,law,relation,unique⟩ := di_factor_embedding_l hE system limit lf (by
    intro a b x y hab hax hby
    obtain_dep ⟨i,_,hai⟩ := system.index.2.1 a (lf.bound_l hax).1
    obtain_dep ⟨j,_,hbj⟩ := system.index.2.1 b (lf.bound_l hby).1
    exact ((lt a b i j x y hai hbj hax hby).mp hab).2) (by
      intro a b i x y hai hbi hax hby
      exact ⟨⟨fun eq => (fn0_function_l (ZF.modelsKP hE) lf).1.2 b x y (eq ▸ hax) hby,
        fun eq => kpair_unique_l E hE.1 (lp a i x hai hax) (eq ▸ lp b i y hbi hby)⟩,
        (lr a b i i x y hai hbi hax hby).trans ⟨And.right,fun h => ⟨rfl,h⟩⟩⟩)
  have eq := unique k map comm
  subst k'
  exact_pack ⟨B,F,D,T,J,O,X,p,H,S,π,N,Rₙ,k,power,table,read,powerC,tableT,readT,range,system,limit,wf,
    embedding,ordered,labelled,onto,relation,l,lf,lp,lt,lr,comm⟩

end YesMetaZFC.SetTheory.Stationary
