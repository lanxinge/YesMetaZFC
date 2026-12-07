import YesMetaZFC.SetTheory.Pmax.Condition.HistoryUniqueness
import YesMetaZFC.SetTheory.Pmax.Closure.CommonPrefixFixed

section _merged_0_PrefixCompare
/-! # 同一共尾前缀的末行与完整图识别 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 只凭严格早期阶段的一致性识别指定极限阶段。
    所有旧腿经原直极限的满覆盖比较，极限自腿由恒等性决定。 -/
theorem cl_history_limit_stage_l {ω z c κ J α β T T' Q Q' G G' H H' δ a A R b B S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (u : Co_trans_history_d Z ω z c κ J α T Q G H)
    (v : Co_trans_history_d Z ω z c κ J β T' Q' G' H')
    (dα : M.mem δ α) (dβ : M.mem δ β) (da : Rd_entry_d δ a Q) (db : Rd_entry_d δ b Q')
    (ta : M.TransitiveSet A) (tb : M.TransitiveSet B) (sa : Smem_d I a A R) (sb : Smem_d I b B S)
    (same : ∀ i, M.mem i δ → Co_history_stage_same_d i Q Q' G G' H H') :
    A = B ∧ a = b ∧ R = S ∧ Co_history_stage_same_d δ Q Q' G G' H H' := by
  obtain_dep ⟨eqA,eqd,eqR,legs⟩ := il_limit_transitive_unique_l Z wf hw u.diagram v.diagram
    u.linear v.linear u.limits v.limits (fun i a ia => by
      obtain_dep ⟨D,U,_,src⟩ := u.model_l Z ia
      exact ⟨D,U,src⟩) lim dα dβ da db sa sb ta tb
    (fun i hi a ia => ((same i hi).model a).mp ia)
    (fun i j hj ij f jf => ((same j hj).arrows i ij f).mp jf)
  refine ⟨eqA,eqd,eqR,?_⟩
  subst B b S
  have read k (kd : M.mem k δ) f : It_map_d G k δ f ↔ It_map_d G' k δ f := by
    obtain_dep ⟨p,kp⟩ := u.leg_l Z dα (.inr kd)
    obtain_dep ⟨q,kq⟩ := v.leg_l Z dβ (.inr kd)
    have eq := legs k kd p q kp kq
    exact ⟨fun kf => u.diagram.map_unique_l Z kp kf ▸ eq.symm ▸ kq,
      fun kf => v.diagram.map_unique_l Z kq kf ▸ eq ▸ kp⟩
  have self f : It_map_d G δ δ f ↔ It_map_d G' δ δ f := by
    obtain_dep ⟨p,dp⟩ := u.leg_l Z dα (.inl rfl)
    obtain_dep ⟨q,dq⟩ := v.leg_l Z dβ (.inl rfl)
    have pm := (u.diagram.elementary δ δ p a A R a A R dp da da sa.1 sa.1).1.1
    have qm := (v.diagram.elementary δ δ q a A R a A R dq db db sb.1 sb.1).1.1
    have eq := (fn0_of_function_l K pm).ext_l Z.1 (fn0_of_function_l K qm) (by
      intro x xa
      obtain_dep ⟨y,_,xy⟩ := pm.2.2 x xa
      obtain_dep ⟨t,_,xt⟩ := qm.2.2 x xa
      exact ⟨x,(u.diagram.identity δ p dp x y xy).symm ▸ xy,
        (v.diagram.identity δ q dq x t xt).symm ▸ xt⟩)
    exact ⟨fun hf => u.diagram.map_unique_l Z dp hf ▸ eq.symm ▸ dq,
      fun hf => v.diagram.map_unique_l Z dq hf ▸ eq ▸ dp⟩
  refine ⟨fun x => ⟨fun dx => u.diagram.model_function.2 δ a x da dx ▸ db,
    fun dx => v.diagram.model_function.2 δ a x db dx ▸ da⟩,?_,?_⟩
  · intro i hi f
    rcases hi with eq | lt
    · exact eq.symm ▸ self f
    · exact read i lt f
  · intro F
    have absent {α T Q G H} (h : Co_trans_history_d Z ω z c κ J α T Q G H) (df : Rd_entry_d δ F H) : False := by
      obtain_dep ⟨_,k,sk⟩ := h.filter_index δ F df
      exact it_successor_not_limit_l Z.1 (lim.1.mem sk.predecessor_mem) sk lim
    exact iff_of_false (absent u) (absent v)

/-- 同一极限以下逐阶段一致的两份完整传递历史，其实际档案中四张图与末行完全相同。 -/
theorem cl_history_limit_tables_eq_l {ω z c κ J α β T T' Q Q' G G' H H' δ a A R b B S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (u : Co_trans_history_d Z ω z c κ J α T Q G H)
    (v : Co_trans_history_d Z ω z c κ J β T' Q' G' H')
    (dα : M.SuccessorOf α δ) (dβ : M.SuccessorOf β δ) (da : Rd_entry_d δ a Q) (db : Rd_entry_d δ b Q')
    (ta : M.TransitiveSet A) (tb : M.TransitiveSet B) (sa : Smem_d I a A R) (sb : Smem_d I b B S)
    (same : ∀ i, M.mem i δ → Co_history_stage_same_d i Q Q' G G' H H') :
    α = β ∧ T = T' ∧ Q = Q' ∧ G = G' ∧ H = H' ∧ a = b ∧ A = B ∧ R = S := by
  obtain_dep ⟨eqA,eqd,eqR,atδ⟩ := cl_history_limit_stage_l Z wf hw lim u v dα.predecessor_mem
    dβ.predecessor_mem da db ta tb sa sb same
  have eq := dα.eq Z.1 dβ
  subst β
  obtain_dep ⟨eqt,eqq,eqg,eqh⟩ := co_history_tables_eq_l Z u v (fun i hi => by
    rcases (dα i).mp hi with lt | he
    · exact same i lt
    · exact (Z.1.eq_of_same_members i δ he).symm ▸ atδ)
  exact_pack ⟨rfl,eqt,eqq,eqg,eqh,eqd,eqA,eqR⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PrefixCompare

section _merged_1_CommonOldCoordinates
/-! # 共同常值映射固定旧档案的模型码、入边和滤子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

noncomputable def Cl_delta_truth_d (j : M.Domain) : Prop :=
  ∀ {n} (φ : Formula 1 n), φ.FreeClosed → φ.IsDelta0 → ∀ ρ η : Env M n,
    (∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) → (Formula.satisfies ρ φ ↔ Formula.satisfies η φ)

include Z in
private theorem cl_old_eval_l {j x x' y y' f f' : M.Domain} (truth : Cl_delta_truth_d j)
    (xx : Rd_entry_d x x' j) (yy : Rd_entry_d y y' j) (ff : Rd_entry_d f f' j) :
    Rd_entry_d x y f ↔ Rd_entry_d x' y' f' := by
  let ρ : Env M 3 := ⟨fun i => [x,y,f].get i,fun _ => x⟩
  let η : Env M 3 := ⟨fun i => [x',y',f'].get i,fun _ => x'⟩
  let φ := rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  exact (rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((truth φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (rd_entry0_delta_l ..)
      ρ η (Fin.cases xx (Fin.cases yy (Fin.cases ff (fun i => i.elim0))))).trans
      (rd_entry0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)))

private theorem cl_old_pair_fixed_l {X V j p a b : M.Domain} (truth : Cl_delta_truth_d j)
    (fn : M.IsSetFunctionFromTo I j X V) (hp : M.mem p X) (pair : KPair_d M p a b)
    (aa : Rd_entry_d a a j) (bb : Rd_entry_d b b j) : Rd_entry_d p p j := by
  obtain_dep ⟨q,_,pq⟩ := fn.2.2 p hp
  let ρ (s : M.Domain) : Env M 3 := ⟨Fin.cases b (Fin.cases a (fun _ => s)),fun _ => a⟩
  let φ : Formula 1 3 := kpair0_m (.bound 2) (.bound 1) .newest
  have mv := truth φ (by simp -implicitDefEqProofs [φ]) (kpair0_delta_l ..) (ρ p) (ρ q)
    (Fin.cases bb (Fin.cases aa (fun _ => pq)))
  have pair' := (kpair0_sat_l Z.1 (ρ q) (.bound 2) (.bound 1) .newest).mp
    (mv.mp ((kpair0_sat_l Z.1 (ρ p) (.bound 2) (.bound 1) .newest).mpr pair))
  exact kpair_unique_l M Z.1 pair' pair ▸ pq

private theorem cl_old_graph_fixed_l {X V j A B f : M.Domain} (truth : Cl_delta_truth_d j)
    (fn : M.IsSetFunctionFromTo I j X V) (hf : M.mem f X)
    (aa : Rd_entry_d A A j) (bb : Rd_entry_d B B j)
    (src : ∀ x, M.mem x A → Rd_entry_d x x j) (dst : ∀ y, M.mem y B → Rd_entry_d y y j)
    (shape : ∀ p, M.mem p f → ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ KPair_d M p x y) :
    Rd_entry_d f f j := by
  obtain_dep ⟨g,_,fg⟩ := fn.2.2 f hf
  let φ : Formula 1 3 := Formula.forallMem .newest (Formula.existsMem (.bound 2)
    (Formula.existsMem (.bound 4) (kpair0_m (.bound 2) (.bound 1) .newest)))
  let ρ (s : M.Domain) : Env M 3 := ⟨Fin.cases s (Fin.cases A (fun _ => B)),fun _ => A⟩
  have sat s : Formula.satisfies (ρ s) φ ↔ ∀ p, M.mem p s →
      ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ KPair_d M p x y := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  have bound := (sat g).mp ((truth φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) (ρ f) (ρ g)
    (Fin.cases fg (Fin.cases aa (fun _ => bb)))).mp ((sat f).mpr shape))
  have eq := Z.1.eq_of_same_members g f fun p => by
    constructor
    · intro hp
      obtain_dep ⟨x,hx,y,hy,pair⟩ := bound p hp
      obtain_dep ⟨q,tag,hq⟩ := (cl_old_eval_l Z truth (src x hx) (dst y hy) fg).mpr ⟨p,pair,hp⟩
      exact kpair_unique_l M Z.1 tag pair ▸ hq
    · intro hp
      obtain_dep ⟨x,hx,y,hy,pair⟩ := shape p hp
      obtain_dep ⟨q,tag,hq⟩ := (cl_old_eval_l Z truth (src x hx) (dst y hy) fg).mp ⟨p,pair,hp⟩
      exact kpair_unique_l M Z.1 tag pair ▸ hq
  exact eq ▸ fg

private theorem cl_old_subset_fixed_l {X V j A B : M.Domain} (truth : Cl_delta_truth_d j)
    (fn : M.IsSetFunctionFromTo I j X V) (a : Rd_entry_d A A j) (bx : M.mem B X)
    (point : ∀ x, M.mem x A → Rd_entry_d x x j) (h : M.MemberSubset B A) :
    Rd_entry_d B B j := by
  obtain_dep ⟨C,_,bc⟩ := fn.2.2 B bx
  let ρ (s : M.Domain) : Env M 2 := ⟨Fin.cases s (fun _ => A),fun _ => A⟩
  let φ : Formula 1 2 := Formula.subset .newest (.bound 1)
  have sub := (Formula.satisfies_subset_iff (ρ C) .newest (.bound 1)).mp
    ((truth φ (by simp -implicitDefEqProofs [φ]) (.atom ..) (ρ B) (ρ C) (Fin.cases bc (fun _ => a))).mp
      ((Formula.satisfies_subset_iff (ρ B) .newest (.bound 1)).mpr h))
  have member x (xa : M.mem x A) : M.mem x B ↔ M.mem x C := by
    let η (s : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => s),fun _ => x⟩
    exact truth (.mem .newest (.bound 1)) (by simp [Definitional.Formula.FreeClosed]) (.mem ..)
      (η B) (η C) (Fin.cases (point x xa) (fun _ => bc))
  have eq := Z.1.eq_of_same_members C B fun x =>
    ⟨fun xc => (member x (sub x xc)).mpr xc,fun xb => (member x (h x xb)).mp xb⟩
  exact eq ▸ bc

/-- 传递载体逐点固定后，带界的成员公式固定其模型码、入边和滤子。 -/
theorem cl_history_coordinates_fixed_l {ω z c κ J α δ T Q G H A W X V j : M.Domain}
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H) (len : M.SuccessorOf α δ)
    (eval : Co_history_eval0_d A α T Q G H z κ J)
    (trW : M.TransitiveSet W) (into : M.MemberSubset W X)
    (ownQ : M.mem Q W) (ownG : M.mem G W) (ownH : M.mem H W)
    (fn : M.IsSetFunctionFromTo I j X V) (truth : Cl_delta_truth_d j)
    (fixed : ∀ t q B S, M.mem t δ → Rd_entry_d t q Q → Smdl_d I q B S →
      Rd_entry_d B B j ∧ ∀ x, M.mem x B → Rd_entry_d x x j) :
    (∀ t q B S, M.mem t δ → Rd_entry_d t q Q → Smdl_d I q B S →
      Rd_entry_d q q j ∧ Rd_entry_d B B j ∧ ∀ x, M.mem x B → Rd_entry_d x x j) ∧
    (∀ s t f, M.mem t δ → (s = t ∨ M.mem s t) → It_map_d G s t f → Rd_entry_d f f j) ∧
    ∀ t U, M.mem t δ → Rd_entry_d t U H → Rd_entry_d U U j := by
  have ord := hist.diagram.order.ordinal.mem len.predecessor_mem
  refine ⟨?_,?_,?_⟩
  · intro t q B S td tq sm
    obtain_dep ⟨bb,point⟩ := fixed t q B S td tq sm
    have qW := (rd_entry_transitive_l trW ownQ tq).2
    have sW := (sm.1.mem_l M trW qW).2
    have ss := cl_old_graph_fixed_l Z truth fn (into S sW) bb bb point point (fun p hp => by
      obtain_dep ⟨x,y,tag⟩ := sm.2.2.1 p hp
      obtain_dep ⟨hx,hy⟩ := sm.2.2.2 x y ⟨p,tag,hp⟩
      exact ⟨x,hx,y,hy,tag⟩)
    exact ⟨cl_old_pair_fixed_l Z truth fn (into q qW) sm.1 bb ss,bb,point⟩
  · intro s t f td st edge
    have sd := st.elim (fun eq => eq.symm ▸ td) (ord.transitive t td s)
    obtain_dep ⟨q,B,S,sq,src⟩ := hist.diagram.model_l Z ((len s).mpr (.inl sd))
    obtain_dep ⟨q',B',S',tq,dst⟩ := hist.diagram.model_l Z ((len t).mpr (.inl td))
    have ff := (hist.diagram.elementary s t f q B S q' B' S' edge sq tq src dst).1.1
    obtain_dep ⟨bb,pt⟩ := fixed s q B S sd sq src
    obtain_dep ⟨bb',pt'⟩ := fixed t q' B' S' td tq dst
    obtain_dep ⟨p,_,pf⟩ := edge
    have fW := (rd_entry_transitive_l trW ownG pf).2
    exact cl_old_graph_fixed_l Z truth fn (into f fW) bb bb' pt pt' (fun p hp => by
      obtain_dep ⟨x,y,tag⟩ := ff.1.1 p hp
      exact ⟨x,ff.input_mem_of_pairMember ⟨p,tag,hp⟩,y,ff.output_mem_of_pairMember ⟨p,tag,hp⟩,tag⟩)
  · intro t U td tU
    obtain_dep ⟨_,s,st⟩ := hist.filter_index t U tU
    have sd := ord.transitive t td s st.predecessor_mem
    obtain_dep ⟨q,_,D,_,S,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,U₀,_,sq,sm,_,_,_,_,_,_,tU₀,rg,_⟩ :=
      eval.2.2.2.2.1 t ((len t).mpr (.inl td)) s st.predecessor_mem st
    obtain_dep ⟨_,src⟩ := (co_member0_iff_l K).mp sm
    obtain_dep ⟨dd,point⟩ := fixed s q D S sd sq src.1
    obtain_dep ⟨_,_,gen⟩ := rg
    have eq := (eval.2.2.2.1.function_l K).2 t U₀ U tU₀ tU
    exact cl_old_subset_fixed_l Z truth fn dd (into U (rd_entry_transitive_l trW ownH tU).2)
      point (eq ▸ gen.2.1)

/-- 沿实际档案运输，已固定的严格早期坐标逐项给出相同历史。 -/
theorem cl_history_prefix_image_l {ω z c κ J α β δ ε T Q G H T' Q' G' H' j : M.Domain}
    (old : Co_trans_history_d Z ω z c κ J α T Q G H)
    (new : Co_trans_history_d Z ω z c κ J β T' Q' G' H')
    (len : M.SuccessorOf α δ) (len' : M.SuccessorOf β ε) (de : M.MemberSubset δ ε)
    (truth : Cl_delta_truth_d j) (qq : Rd_entry_d Q Q' j) (gg : Rd_entry_d G G' j) (hh : Rd_entry_d H H' j)
    (fix : ∀ t, M.mem t δ → Rd_entry_d t t j)
    (model : ∀ t q, M.mem t δ → Rd_entry_d t q Q → Rd_entry_d q q j)
    (arrows : ∀ s t f, M.mem t δ → (s = t ∨ M.mem s t) → It_map_d G s t f → Rd_entry_d f f j)
    (filters : ∀ t U, M.mem t δ → Rd_entry_d t U H → Rd_entry_d U U j) :
    ∀ t, M.mem t δ → Co_history_stage_same_d t Q Q' G G' H H' := by
  have δord := old.diagram.order.ordinal.mem len.predecessor_mem
  intro t td
  have oldt := (len t).mpr (.inl td)
  have newt := (len' t).mpr (.inl (de t td))
  refine ⟨?_,?_,?_⟩
  · intro q
    obtain_dep ⟨q₀,_,_,tq,_,_⟩ := old.rows t oldt
    have tq' := (cl_old_eval_l Z truth (fix t td) (model t q₀ td tq) qq).mp tq
    exact ⟨fun h => old.diagram.model_function.2 t q₀ q tq h ▸ tq',
      fun h => new.diagram.model_function.2 t q₀ q tq' h ▸ tq⟩
  · intro s st f
    have sd := st.elim (fun e => e.symm ▸ td) (δord.transitive t td s)
    obtain_dep ⟨g,sg⟩ := old.leg_l Z oldt st
    let ρ : Env M 4 := ⟨fun i => [G,s,t,g].get i,fun _ => s⟩
    let η : Env M 4 := ⟨fun i => [G',s,t,g].get i,fun _ => s⟩
    let φ := it_map0_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
    have moved := truth φ (it_map0_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (it_map0_delta_l ..)
      ρ η (Fin.cases gg (Fin.cases (fix s sd) (Fin.cases (fix t td)
        (Fin.cases (arrows s t g td st sg) (fun i => i.elim0)))))
    have sg' := it_map0_iff_l.mp ((it_map0_sat_l Z.1 η ..).mp
      (moved.mp ((it_map0_sat_l Z.1 ρ ..).mpr (it_map0_iff_l.mpr sg))))
    exact ⟨fun h => old.diagram.map_unique_l Z sg h ▸ sg',
      fun h => new.diagram.map_unique_l Z sg' h ▸ sg⟩
  · intro U
    have forward (B : M.Domain) (tB : Rd_entry_d t B H) :=
      (cl_old_eval_l Z truth (fix t td) (filters t B td tB) hh).mp tB
    refine ⟨forward U,fun h => ?_⟩
    obtain_dep ⟨_,s,st⟩ := new.filter_index t U h
    obtain_dep ⟨B,tB,_⟩ := old.steps.2 t s oldt st
    exact new.steps.1.2 t B U (forward B tB) h ▸ tB

variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)

/-- 从原极限档案直接固定其每张严格早期模型码、入边图及实际泛型滤子。 -/
theorem Cl_limit_row_table_d.archive_coordinates_fixed_l
    {ω Ω z δ a E F N J X U R G c P C T V e j D k b B i l Y W L J₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I₀ E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ A, M.mem A J₀ → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I₀ δ X U R c G P C T) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (iso : Wc_iso_d C T V e) (fn : M.IsSetFunctionFromTo I₀ j X V)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e)
    (il : M.mem i l) (iy : Rd_entry_d i Y N) (ij : Rd_entry_d i L J)
    (lw : Rd_entry_d l W N) (lj : Rd_entry_d l J₀ J) :
    ∃ p r, ∃ _root : Co_pmax_condition_d Z₀ ω Ω z p, ∃ v : Fin 19 → M.Domain,
      Rd_entry_d i p E ∧ M.mem r W ∧ Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧ v 12 = Y ∧ v 15 = L ∧
      (∀ t q A S, M.mem t δ → Rd_entry_d t q (v 3) → Smdl_d I₀ q A S →
        Rd_entry_d q q j ∧ Rd_entry_d A A j ∧ ∀ x, M.mem x A → Rd_entry_d x x j) ∧
      (∀ s t f, M.mem t δ → (s = t ∨ M.mem s t) → It_map_d (v 4) s t f → Rd_entry_d f f j) ∧
      ∀ t A, M.mem t δ → Rd_entry_d t A (v 5) → Rd_entry_d A A j := by
  obtain_dep ⟨p,r,root,v,ip,rW,tuple,cert,vy,vj,fixed⟩ :=
    h.archive_carriers_fixed_l CM wf hw zero ef u sub norm avoid rel pool model iso read il iy ij lw lj
  obtain_dep ⟨d,S,Q,work,_⟩ := h.theory l W J₀ lw lj
  have lω := (h.models.2 l).mpr ⟨W,lw⟩
  have into : M.MemberSubset W X := fun x hx => (h.union x).mpr ⟨l,lω,W,lw,hx⟩
  have own := Rt_tuple_d.members_l tuple work.transitive rW
  have truth : Cl_delta_truth_d j := h.common_delta_l CM hw u rel pool model raw iso read
  obtain ⟨_,r₀⟩ := root.row_l Z₀ wf hw
  obtain_dep ⟨hist,succ,_,_,_,_,_,_,_,eval⟩ := cl_limit_record_read_l Z₀ hw root r₀ cert
  exact_pack ⟨p,r,root,v,ip,rW,tuple,cert,vy,vj,cl_history_coordinates_fixed_l Z₀ hist succ eval
    work.transitive into (own 3) (own 4) (own 5) fn truth fixed⟩

/-- 同一次同时超幂搬运实际极限档案。两份普通历史逐项相同直到旧高度，
    且从旧高度到新高度的普通尾腿恰是原行上的共同常值嵌入。 -/
theorem Cl_limit_row_table_d.archive_tail_l
    {ω Ω z δ a E F N J X U R G c P C T V e j D k b B β i l Y W L J₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I₀ E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ A, M.mem A J₀ → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I₀ δ X U R c G P C T) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (iso : Wc_iso_d C T V e) (fn : M.IsSetFunctionFromTo I₀ j X V)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e)
    (δβ : M.mem δ β) (jδ : Rd_entry_d δ β j) (fix : ∀ t, M.mem t δ → Rd_entry_d t t j)
    (il : M.mem i l) (iy : Rd_entry_d i Y N) (ij : Rd_entry_d i L J)
    (lw : Rd_entry_d l W N) (lj : Rd_entry_d l J₀ J) :
    ∃ p r, ∃ root : Co_pmax_condition_d Z₀ ω Ω z p, ∃ v w : Fin 19 → M.Domain, ∃ g,
      Rd_entry_d i p E ∧ M.mem r W ∧ Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧ v 12 = Y ∧ v 15 = L ∧
      (∀ n, Rd_entry_d (v n) (w n) j) ∧ w 10 = β ∧ Cl_limit_record_d ω z β (w 17) p w ∧
      Co_trans_history_d Z₀ ω z root.c root.k.val root.J.val (w 1) (w 2) (w 3) (w 4) (w 5) ∧
      (∀ t, (t = δ ∨ M.mem t δ) → Co_history_stage_same_d t (v 3) (w 3) (v 4) (w 4) (v 5) (w 5)) ∧
      It_map_d (w 4) δ β g ∧ ∀ x y, Rd_entry_d x y g ↔ M.mem x Y ∧ Rd_entry_d x y j := by
  let K₀ := ZF.modelsKP Z₀
  obtain_dep ⟨p,r,root,v,ip,rW,tuple,cert,vy,vj,charts,arrows,filters⟩ :=
    h.archive_coordinates_fixed_l CM wf hw zero ef u sub norm avoid rel pool model raw iso fn read il iy ij lw lj
  obtain_dep ⟨_,basis⟩ := root.row_l Z₀ wf hw
  obtain_dep ⟨old,succ,last,tr,sm,_,_,_,_,eval⟩ := cl_limit_record_read_l Z₀ hw root basis cert
  obtain_dep ⟨d,S,Q,work,_⟩ := h.theory l W J₀ lw lj
  have own := Rt_tuple_d.members_l tuple work.transitive rW
  have lω := (h.models.2 l).mpr ⟨W,lw⟩
  have into : M.MemberSubset W X := fun x hx => (h.union x).mpr ⟨l,lω,W,lw,hx⟩
  obtain ⟨w,img⟩ := Classical.axiomOfChoice (fun n => by
    obtain_dep ⟨y,_,vy⟩ := fn.2.2 (v n) (into (v n) (own n))
    exact (show ∃ y, Rd_entry_d (v n) y j from ⟨y,vy⟩))
  have truth : Cl_delta_truth_d j := h.common_delta_l CM hw u rel pool model raw iso read
  have mapped (s t s' t' g g' : M.Domain) (ss : Rd_entry_d s s' j) (tt : Rd_entry_d t t' j)
      (gg : Rd_entry_d g g' j) : It_map_d (v 4) s t g ↔ It_map_d (w 4) s' t' g' := by
    let ρ : Env M 4 := ⟨fun i => [v 4,s,t,g].get i,fun _ => s⟩
    let η : Env M 4 := ⟨fun i => [w 4,s',t',g'].get i,fun _ => s'⟩
    let φ := it_map0_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
    have moved := truth φ (it_map0_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (it_map0_delta_l ..)
      ρ η (Fin.cases (img 4) (Fin.cases ss (Fin.cases tt (Fin.cases gg (fun i => i.elim0)))))
    exact it_map0_iff_l.symm.trans ((it_map0_sat_l Z₀.1 ρ ..).symm.trans
      (moved.trans ((it_map0_sat_l Z₀.1 η ..).trans it_map0_iff_l)))
  let ρ : Env M 19 := ⟨v,fun _ => v 0⟩
  let η : Env M 19 := ⟨w,fun _ => v 0⟩
  let ζ : Fin 19 → Term 19 := .bound
  have moved : Co_strength_check0_d w := (co_strength_check0_sat_l K₀ η ζ).mp
    ((truth _ (co_strength_check0_m_freeClosed _ (fun _ => rfl)) (co_strength_check0_delta_l ζ) ρ η img).mp
      ((co_strength_check0_sat_l K₀ ρ ζ).mpr cert.1))
  have dEq : w 10 = β := fn.1.2 δ _ _ (cert.2.2.1 ▸ img 10) jδ
  have memz := (old.diagram.model_domain z).mpr ⟨root.c,old.first⟩
  have zd := ((succ z).mp memz).resolve_right (fun e => by
    obtain_dep ⟨t,td⟩ := work.limit.2.1
    exact zero t ((e t).mpr td))
  obtain_dep ⟨cc,_,rootFix⟩ := charts z root.c root.D root.R zd old.first root.src.1
  have zEq : w 6 = z := fn.1.2 z _ _ (cert.2.1 ▸ img 6) (fix z zd)
  have rootCoords : v 7 = root.k.val ∧ v 8 = root.J.val ∧ v 9 = root.c ∧ v 16 = root.a.val := by
    obtain_dep ⟨_,_,_,_,_,D,S,code,chart,height⟩ := cert
    have eq := rt_tuple_inj_l code root.code
    have dEq : D = root.D := congrFun eq 0
    obtain_dep ⟨_,member⟩ := (co_member0_iff_l K₀).mp chart
    exact ⟨cl_upper_height_unique_l Z₀ (dEq ▸ height) (cl_condition_height_l Z₀ root),
      congrFun eq 1,(smem_unique_l I₀ Z₀.1 (dEq ▸ member) root.src).1,congrFun eq 2⟩
  obtain_dep ⟨kr,jr,cr,ar⟩ := rootCoords
  have kEq : w 7 = root.k.val := fn.1.2 _ _ _ (kr ▸ img 7) (rootFix _ root.k.property)
  have jEq : w 8 = root.J.val := fn.1.2 _ _ _ (jr ▸ img 8) (rootFix _ root.J.property)
  have cEq : w 9 = root.c := fn.1.2 _ _ _ (cr ▸ img 9) cc
  have aEq : w 16 = root.a.val := fn.1.2 _ _ _ (ar ▸ img 16) (rootFix _ root.a.property)
  have newRecord : Cl_limit_record_d ω z β (w 17) p w := by
    have kδ : Rd_entry_d (w 7) β (w 14) := dEq ▸
      (cl_old_eval_l Z₀ truth (img 7) (img 10) (img 14)).mp
        (cert.2.2.1.symm ▸ (show Rd_entry_d (v 7) δ (v 14) from cert.2.2.2.2.1))
    refine_pack ⟨moved,zEq,dEq,rfl,kδ,root.D,root.R,?_,?_,?_⟩
    · have code : Rt_tuple_d (fun i : Fin 3 => [root.D,w 8,w 16].get i) p :=
        jEq.symm ▸ aEq.symm ▸ root.code
      exact code
    · exact cEq.symm ▸ (co_member0_iff_l K₀).mpr ⟨root.transitive,root.src⟩
    · exact kEq.symm ▸ cl_condition_height_l Z₀ root
  have newEval : Co_history_eval0_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) z root.k.val root.J.val := by
    have check : Co_history_eval0_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) := moved.1
    rw [zEq,kEq,jEq] at check
    exact check
  have first : Rd_entry_d z root.c (w 3) := zEq ▸ cEq ▸ moved.2.2.1
  have new := co_history_eval_transitive_l Z₀ hw first basis newEval
  have next : M.SuccessorOf (w 1) β := dEq ▸ moved.2.1
  have newβ := next.predecessor_mem
  have calcδ := new.diagram.order.ordinal.transitive β newβ δ δβ
  have same := cl_history_prefix_image_l Z₀ old new succ next
    ((new.diagram.order.ordinal.mem newβ).transitive δ δβ) truth (img 3) (img 4) (img 5) fix
    (fun t q td tq => by
      obtain_dep ⟨A,S,_,sm⟩ := old.model_l Z₀ tq
      exact (charts t q A S td tq sm.1).1) arrows filters
  obtain_dep ⟨d,A,S,dd,tr',mem'⟩ := new.rows δ calcδ
  obtain_dep ⟨eqA,eqd,eqS,atδ⟩ := cl_history_limit_stage_l Z₀ wf hw work.limit old new succ.predecessor_mem calcδ
    last dd tr tr' sm mem' same
  obtain_dep ⟨g,edge⟩ := new.leg_l Z₀ newβ (.inr δβ)
  have tip : Rd_entry_d β (w 11) (w 3) := dEq ▸ moved.2.2.2.1
  have ms := (co_member0_iff_l K₀).mp moved.2.2.2.2.1
  have gf := (new.diagram.elementary δ β g d A S (w 11) (w 12) (w 13) edge dd tip mem'.1 ms.2.1).1.1
  have gY : M.IsSetFunctionFromTo I₀ g Y (w 12) := vy ▸ eqA.symm ▸ gf
  have yW := vy ▸ own 12
  have compare x (xy : M.mem x Y) : ∃ y, Rd_entry_d x y j ∧ Rd_entry_d x y g := by
    obtain_dep ⟨y,_,xyj⟩ := fn.2.2 x (into x (work.transitive Y yW x xy))
    obtain_dep ⟨s,sd,f,t,sf,tx⟩ := old.limits δ (v 11) (v 12) (v 13) succ.predecessor_mem work.limit
      last sm.1 x (vy.symm ▸ xy)
    have sα := (succ s).mpr (.inl sd)
    obtain_dep ⟨q,Q',S',sq,sc⟩ := old.diagram.model_l Z₀ sα
    have aa := (old.diagram.elementary s δ f q Q' S' (v 11) (v 12) (v 13) sf sq last sc sm.1).1.1
    have tt := (charts s q Q' S' sd sq sc).2.2 t (aa.input_mem_of_pairMember tx)
    obtain_dep ⟨f',_,ff'⟩ := fn.2.2 f (into f (by
      obtain_dep ⟨q,_,qf⟩ := sf
      exact (rd_entry_transitive_l work.transitive (own 4) qf).2))
    have nf := (mapped s δ s β f f' (fix s sd) jδ ff').mp sf
    have nfy := (cl_old_eval_l Z₀ truth tt xyj ff').mp tx
    have nf₀ := (atδ.arrows s (.inr sd) f).mp sf
    obtain_dep ⟨y',_,gg⟩ := gY.2.2 x xy
    have eq := (new.diagram.elementary s β f' q Q' S' (w 11) (w 12) (w 13) nf
      (((same s sd).model q).mp sq) tip sc ms.2.1).1.1.1.2 t y' y
      (new.diagram.comp s δ β f g f' nf₀ edge nf t x y' tx gg) nfy
    exact ⟨y,xyj,eq ▸ gg⟩
  refine_pack ⟨p,r,root,v,w,g,ip,rW,tuple,cert,vy,vj,img,dEq,newRecord,new,
    fun t ht => ht.elim (fun e => e.symm ▸ atδ) (same t),edge,?_⟩
  intro x y
  constructor
  · intro hxy
    have hx := gY.input_mem_of_pairMember hxy
    obtain_dep ⟨y',yj,yg⟩ := compare x hx
    exact ⟨hx,gY.1.2 x y' y yg hxy ▸ yj⟩
  · rintro ⟨hx,hxy⟩
    obtain_dep ⟨y',yj,yg⟩ := compare x hx
    exact fn.1.2 x y' y yj hxy ▸ yg

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CommonOldCoordinates
