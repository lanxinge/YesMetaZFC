import YesMetaZFC.SetTheory.Stationary.CountableSharpGenericHull
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.SingleCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyBranchLimit
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionEmbedding
import YesMetaZFC.SetTheory.LargeCardinal.Demand.SynchronizedProjection
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedRepresentation

/-! # 从原吸收枝读取同一对互补树的实际投影 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (Z₀ : M.Models ZF)

private set_predicate Cr_absorb_native_d / cr_absorb_m (P U w J A F T S) in M using Z₀.1, (kp_pair_l (ZF.modelsKP Z₀)) :=
  ⟪Formula.satisfies_isCartesianProduct_iff(A,w,J) ∧ cr_force_cover_sat_l(P,U,w,A,F,T,S)⟫

end

/-- 同枝方块的两条复合腿在原树参数上相同。原极限树像的外部枝因此给出
    地面原树的同符号外部枝。这里允许实数及整条枝都不属于小极限。 -/
theorem cr_copy_sign_l {ω α c W R d X E o U Q G H Q' G' b π : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I d X E) (tx : M.TransitiveSet X) (cert : Zc_model_d I ω d X E)
    (dst : Smem_d I c W R) (rank : V_d I α W) (lim : M.IsLimitOrdinal α)
    (map : Smap_d I ω d c X W π) (limit : Ic_branch_limit_d Z ω U Q G H Q' G' o W π α b)
    {a N V P f : M.Domain} (mdl : Smem_d I a N V) (tr : M.TransitiveSet N)
    (cone : It_cone_d I ω b Q G a N V P) (leg : Rd_entry_d o f P) (root : Smap_d I ω d a X N f)
    {j : (smdl_structure_l I (R := E) src.1.2.1).Domain → (smdl_structure_l I (R := V) mdl.1.2.1).Domain}
    (elem : Pe_d j) (read : ∀ t, Rd_entry_d t.val (j t).val f)
    {w h y s t : (smdl_structure_l I (R := E) src.1.2.1).Domain}
    (chart : Tp_chart_d (ZFC.models_zf_l (cert.native_l I Z hw)) w h y s t) (wval : w.val = ω)
    {Y F T x : M.Domain} (iy : Rd_entry_d y.val Y π) (is : Rd_entry_d s.val F π) (it : Rd_entry_d t.val T π)
    (fx : Fn0_d ω ω x) (p : Tp_projection_d I ω ω (j y).val (j s).val (j t).val x) :
    Tp_projection_d I ω ω Y F T x := by
  obtain_dep ⟨_,_,_,_,_,M₂,_,P₂,A₂,_,a₂,S₂,_,_,_,_,_,tr₂,cone₂,hA,vA,ma₂,_,lift,_,_,factor⟩ := limit.2
  have bo := (cone.domain o).mpr ⟨f,leg⟩
  obtain_dep ⟨g,hg⟩ := (cone₂.domain o).mp bo
  obtain_dep ⟨_,_,c₀,R₀,l,src₀,cut,ml⟩ := lift g hg
  obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 src₀ dst
  obtain_dep ⟨k,mk,comm⟩ := factor a N V P f g cone leg hg
  have tW := v_transitive_l I rank
  have tA := vA.transitive_l tr₂ hA
  let C := cert.native_l I Z hw
  let CW := map.native_models_l Z hw src.1 dst.1 C
  let CN := root.native_models_l Z hw src.1 mdl.1 C
  obtain_dep ⟨u,eu,ru⟩ := map.project_l I Z hw src.1 dst.1
  obtain_dep ⟨v,ev,rv⟩ := ml.project_l I Z hw dst.1 ma₂.1
  -- 两条根腿把同一个原参数送到共同秩段中的同一个对象。
  have sq t : Rd_entry_d (j t).val (v (u t)).val k :=
    comm t.val (j t).val (u t).val (v (u t)).val (read t) (ru t) ((cut.2 _ _).mp (rv (u t))).2
  have wX : M.mem ω X := wval ▸ w.property
  have eqW : (u w).val = ω := map.1.1.1.2 ω _ ω (wval ▸ ru w) (map.omega_l I Z hw tx tW src dst wX)
  have eqN : (j w).val = ω := root.1.1.1.2 ω _ ω (wval ▸ read w) (root.omega_l I Z hw tx tr src mdl wX)
  -- 极限秩层容纳 ω 上的全部二元关系，故可在地面根图上使用旧实数的投影绝对性。
  have fn := fn0_function_l (ZF.modelsKP Z) fx
  have xW := v_relation_mem_l I rank lim (eqW ▸ (u w).property) (F := x) (fun p hp => by
    obtain_dep ⟨i,n,c⟩ := fn.1.1 p hp
    have e : Rd_entry_d i n x := ⟨p,c,hp⟩
    exact ⟨i,fn.input_mem_of_pairMember e,n,fn.output_mem_of_pairMember e,c⟩)
  let x₀ : {t // M.mem t W} := ⟨x,xW⟩
  have base := chart.map_l (ZFC.models_zf_l C) (ZFC.models_zf_l CW) eu
  have large := base.real_image_l Z hw dst ma₂ tW tA CW ml ev rv (x := x₀) eqW fx
  have little := (chart.map_l (ZFC.models_zf_l C) (ZFC.models_zf_l CN) elem).external_l Z mdl tr CN (eqN.symm ▸ hw)
  have moved := p.smap_l Z hw tr tA mdl ma₂ mk (eqN ▸ (j w).property) (sq y) (sq t)
    (by simpa only [eqN] using little.1) large.1
  have back := large.2.mpr moved
  have ey := map.1.1.1.2 _ _ _ (ru y) iy
  have es := map.1.1.1.2 _ _ _ (ru s) is
  have et := map.1.1.1.2 _ _ _ (ru t) it
  simpa only [ey,es,et] using back

/-- 投影证据只包含实际同步枝及其标记所选的完备塔。 -/
noncomputable def Cr_sync_thread_d (Z₀ : M.Models ZF) (ω o Y F D x A₀ F₀ M₀ U₀ : M.Domain)
    (μ : Td_mark_context_m M) : Prop :=
  ∃ w h k, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z₀)) w ω Y ∧ Branch_d F D w ∧
    Td_sync_columns_d Z₀ ω μ.Y w x h k ∧ Td_thread_complete_d Z₀ ω o μ.Y A₀ F₀ h M₀ U₀

/-- 直接由同步枝和同一测度池恢复背景良基复制，再读取原地面投影。 -/
theorem cr_sync_thread_sound_l {ω o d X E c W R π α z W' L' B₀ q C V ν H₀ Y₀ F₀ D x A₀ F₁ M₀ U₀ : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x o)
    (src : Smem_d I d X E) (tr : M.TransitiveSet X) (cert : Zc_model_d I ω d X E)
    (dst : Smem_d I c W R) (map : Smap_d I ω d c X W π) (rank : V_d I α W) (lim : M.IsLimitOrdinal α)
    {w h y s t : (smdl_structure_l I (R := E) src.1.2.1).Domain}
    (chart : Tp_chart_d (ZFC.models_zf_l (cert.native_l I Z hw)) w h y s t) (wval : w.val = ω)
    {Y F U : M.Domain} (iy : Rd_entry_d y.val Y π) (is : Rd_entry_d s.val F π) (it : Rd_entry_d t.val U π)
    (pool : Td_mark_pool_d Z ω o d X C V μ) (objects : M.IsSetInjectionFromTo I ν V ω)
    (tables : Td_sync_tables_d Z ω o y.val t.val C ν p) (sync : Td_sync_tree_d Z ω μ p H₀ Y₀ F₀ D)
    (work : Td_work_pool_d Z μ o X W π z W' α q L') (bad : Td_bad_marks_d Z ω L' B₀ μ)
    (classify : ∀ h, Td_thread_complete_d Z ω o μ.Y A₀ F₁ h M₀ U₀ → ¬ M.mem h B₀)
    (fx : Fn0_d ω ω x) (path : Cr_sync_thread_d Z ω o Y₀ F₀ D x A₀ F₁ M₀ U₀ μ) :
    Tp_projection_d I ω ω Y F U x := by
  obtain_dep ⟨w₀,h₀,k,fw,path,cols,threads⟩ := path
  have mark := cols.mark_branch_l Z (pool.time ▸ pool.tree) hw ((sync.branch_iff_l Z hw fw).mp path)
  obtain_dep ⟨f,B,L,H,Q',G',tree,_,trace,hist,first,cut⟩ := pool.marked_run_l Z CM work empty cols.mark mark
  obtain_dep ⟨K,J,tests⟩ := sync.tests_l Z CM tables hw pool objects
    (show Td_sync_path_d Z ω Y₀ F₀ D (L 0) (L 1) (L 2) (L 3) B x h₀ f μ from ⟨w₀,k,fw,path,cols,trace⟩)
  have good : It_wf_branch_d Z ω ω (L 0) Q' G' B :=
    Classical.byContradiction (fun no => classify h₀ threads ((bad.bad cols.mark mark trace cut hist.diagram).mpr no))
  have limit := hist.branch_limit_l Z tree empty first good
  obtain_dep ⟨a,N,R₀,P,_,_,_,_,_,_,_,_,_,mdl,nt,cone,_⟩ := limit.2
  obtain_dep ⟨n,_,nw⟩ := hw.1.1
  obtain_dep ⟨b,bb,_⟩ := limit.1.1.cofinal n nw
  have ob := limit.1.1.down o b (tree.diagram.order.root_l Z empty b (limit.1.1.subset b bb)) bb
  obtain_dep ⟨e,leg⟩ := (cone.domain o).mp ob
  have root := cone.elementary o e d X E leg (tree.root o empty) src.1
  obtain_dep ⟨j,elem,read⟩ := root.project_l I Z hw src.1 mdl.1
  have cn := (cert.map_l Z hw mdl.1 root).native_l I Z hw
  have eq : (j w).val = ω := root.1.1.1.2 ω _ ω (wval ▸ read w)
    (root.omega_l I Z hw tr nt src mdl (wval ▸ w.property))
  have chart' := chart.map_l (ZFC.models_zf_l (cert.native_l I Z hw)) (ZFC.models_zf_l cn) elem
  have space : Fseq_space_d I ω (j y).val (j s).val := by
    simpa only [eq] using (chart'.external_l Z mdl nt cn (eq.symm ▸ hw)).1
  let N' := smdl_structure_l I (R := R₀) mdl.1.2.1
  have inj : Function.Injective (Subtype.val : N'.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have target := image_tree_l Subtype.val inj (smem_full_l I mdl nt) chart'.2.2.2
  have proj := tests.projection_l Z tree empty limit.1.1 cone mdl nt leg (read y) (read t) space target fx
  exact cr_copy_sign_l CM hw src tr cert dst rank lim map limit mdl nt cone leg root elem read chart wval iy is it fx proj

/-- 用同一条吸收枝产生的实际坍缩商，读取被吸收实数的正或负投影。
    投影经传递呈示成为背景中的实际分支，沿用原根树和原迭代映射。 -/
theorem ag_signed_cover_l {Ω c X R z Q G b f H x : M.Domain} (hw : M.IsOmega Ω)
    (src : Smem_d I c X R) (cert : Zc_model_d I Ω c X R)
    {ω κ δ A J Y F T S : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    {p : Ag_forcing_d (ZFC.models_zf_l (cert.native_l I Z hw)) ω κ δ A}
    (s : Ag_system_d (ZFC.models_zf_l (cert.native_l I Z hw)) p)
    {r : Ag_branch_d Z Ω z c X Q G b (fun i => (s.aux_params_l (ZFC.models_zf_l (cert.native_l I Z hw)) i).val) f}
    (inh : ∃ a, (smdl_structure_l I (R := R) src.1.2.1).mem a κ)
    (small : (smdl_structure_l I (R := R) src.1.2.1).CardinalLessOrEqual
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert.native_l I Z hw)))) κ δ)
    (inf : (smdl_structure_l I (R := R) src.1.2.1).IsInfiniteCardinal
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert.native_l I Z hw)))) ω δ)
    (pair : (smdl_structure_l I (R := R) src.1.2.1).IsCartesianProduct
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert.native_l I Z hw)))) Y ω J)
    (cover : Cr_force_cover_d p.P p.U ω Y F T S) (real : Ag_real_d Z r H x) (fx : Fn0_d Ω Ω x) :
    let N := smdl_structure_l I (R := R) src.1.2.1
    let N' := smdl_structure_l I (R := r.W) r.target.1.2.1
    ∃ j : N.Domain → N'.Domain, Pe_d j ∧ (∀ t, Rd_entry_d t.val (j t).val r.j) ∧
      (Tp_projection_d I Ω Ω (j Y).val (j F).val (j T).val x ∨
        Tp_projection_d I Ω Ω (j Y).val (j F).val (j S).val x) := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let N' := smdl_structure_l I (R := r.W) r.target.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  have CN' := (cert.map_l Z hw r.target.1 r.map).native_l I Z hw
  obtain_dep ⟨j,elem,read⟩ := r.map.project_l I Z hw src.1 r.target.1
  let ξ : Env N 8 := ⟨fun i => [p.P,p.U,ω,J,Y,F,T,S].get i,fun _ => ω⟩
  let ρ : Env N' 8 := ⟨fun i => [r.w 3,r.w 4,r.w 0,j J,j Y,j F,j T,j S].get i,fun _ => r.w 0⟩
  have edges : ∀ i, Rd_entry_d (ξ.bound i).val (ρ.bound i).val r.j :=
    Fin.cases (r.images 3) (Fin.cases (r.images 4) (Fin.cases (r.images 0) (Fin.cases (read J)
      (Fin.cases (read Y) (Fin.cases (read F) (Fin.cases (read T) (Fin.cases (read S) (fun i => Fin.elim0 i))))))))
  let ψ := cr_absorb_m (.bound 0 : Term 8) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have cl : ψ.FreeClosed := cr_absorb_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  have sat := (cr_absorb_sat_l native ξ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr
    ⟨pair,cover⟩
  obtain_dep ⟨pair',cover'⟩ := (cr_absorb_sat_l r.native ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7)).mp ((smap_source_l I Z hw src.1 r.target.1 r.map ψ cl ξ ρ edges).mp sat)
  obtain_dep ⟨H',_,g,ZE,W,e,_,_,_,ei,ef,base,u,ux⟩ :=
    real.collapse_l Z hw src native s inh small inf (fn0_function_l (ZF.modelsKP Z) fx).1.1
  let E := extension_l N' r.native (r.w 3) (r.w 4) (r.w 3) (fun q => M.mem q.val H')
  obtain_dep ⟨O,_⟩ := r.dense_data_l Z hw src native s
  obtain_dep ⟨q,hq⟩ := g.inhabited
  obtain_dep ⟨k,kc,kf,ki⟩ := check_map_l O r.native g hq
  have ground a := (gval_check_map_l O r.native g hq k kc a (k a)).mpr rfl
  have same a : e (k a) = a.val := base a (k a) (ground a)
  have w : e (k (r.w 0)) = Ω := (same _).trans r.omega
  let τ : Env E 3 := ⟨fun i => [k (r.w 0),k (r.w 0),u].get i,fun _ => u⟩
  have realE : Fn0_d (k (r.w 0)) (k (r.w 0)) u := by
    let χ : Env M 3 := ⟨fun i => [Ω,Ω,x].get i,fun _ => x⟩
    let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
    have hφ : φ.FreeClosed := fn0_m_freeClosed _ _ _ rfl rfl rfl
    have eχ : (image_env_l e τ).bound = χ.bound := funext
      (Fin.cases w (Fin.cases w (Fin.cases ux (fun i => Fin.elim0 i))))
    exact (fn0_sat_l ZE.1 τ (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (fn0_delta_l ..) τ).mpr ((Formula.closed_env_l φ hφ eχ).mpr
        ((fn0_sat_l Z.1 χ (.bound 0) (.bound 1) (.bound 2)).mpr fx)))
  have total : Cr_tree_total_d ZE (fun i => [k (r.w 0),k (j Y),k (j F),k (j T),k (j S)].get i) :=
    cover'.truth_l CN' O g k ground
  have pairN : N'.IsCartesianProduct (kp_pair_l (ZF.modelsKP r.native)) (j Y) (r.w 0) (j J) := pair'
  have pairE := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) k ki kf pairN
  refine ⟨j,elem,read,(total u realE).imp ?_ ?_⟩
  · intro branch
    have ht : Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (k (r.w 0)) (k (r.w 0)) (k (j Y)) (k (j F)) (k (j T)) u := branch
    simpa only [w,same,r.omega,ux] using (Tp_projection_d.image_l ZE Z e ei ef pairE ht)
  · intro branch
    have hs : Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (k (r.w 0)) (k (r.w 0)) (k (j Y)) (k (j F)) (k (j S)) u := branch
    simpa only [w,same,r.omega,ux] using (Tp_projection_d.image_l ZE Z e ei ef pairE hs)

private theorem cr_cover_order_l {N : Structure.{u}} (ZN : N.Models ZF) {B U U' w Y F T S : N.Domain}
    (h : ∀ p q, N.mem p B → N.mem q B → (Entry_d N p q U ↔ Entry_d N p q U'))
    (c : Cr_force_cover_d B U w Y F T S) : Cr_force_cover_d B U' w Y F T S := by
  intro b hb ne
  obtain_dep ⟨τ,names,force⟩ := c b hb ne
  have name i := check_name_l N (check_range_l N ZN) hb (names i)
  let ξ : Env N 5 := ⟨τ,fun _ => b⟩
  let ρ : Env N 5 := ⟨τ,fun _ => τ 0⟩
  have namesρ (t : Term 5) : Name_d N B (t.eval ρ) := by
    cases t with
    | bound i => exact name i
    | free _ => exact name 0
  have force₁ : Forces_d N B U B cr_tree_total_m ρ b :=
    (forces_env_l ZN.1 cr_tree_total_m cr_tree_total_m_freeClosed ξ ρ (fun _ => rfl) b).mp force
  have force₂ : Forces_d N B U' B cr_tree_total_m ρ b :=
    (forces_order_l (z := B) h ZN cr_tree_total_m ρ namesρ b hb).mp force₁
  exact ⟨τ,names,(forces_env_l ZN.1 cr_tree_total_m cr_tree_total_m_freeClosed ρ ξ (fun _ => rfl) b).mp force₂⟩

/-- 同时保留正负投影、集中完备塔以及原运行的吸收数据。 -/
noncomputable def Cr_absorption_real_d {N : Structure.{u}} (native : N.Models ZF) (a : Fin 10 → N.Domain)
    (v : N.Domain → M.Domain)
    {p : Ag_forcing_d native (a 0) (a 8) (a 9) (a 0)} (s : Ag_system_d native p)
    (Ω z d X W i α Y F T S C h σ Y₀ F₀ T₁ S₁ H₂ Y₂ F₂ T₂ S₂ U_t : M.Domain)
    (μ : Td_mark_context_m M) : Prop :=
  ∀ x, Fn0_d Ω Ω x →
    ((Tp_projection_d I Ω Ω Y F T x ↔ Tp_projection_d I Ω Ω Y₂ F₂ T₂ x) ∧
    (Tp_projection_d I Ω Ω Y F S x ↔ Tp_projection_d I Ω Ω Y₂ F₂ S₂ x) ∧
    (Tp_projection_d I Ω Ω Y₂ F₂ T₂ x ↔ Td_measured_projection_d Ω H₂ Y₂ T₂ U_t x) ∧
    (Tp_projection_d I Ω Ω Y₂ F₂ S₂ x ↔ Td_measured_projection_d Ω H₂ Y₂ S₂ U_t x)) ∧
    ∃ f,
      Ag_trace_d Z Ω Ω (v s.A) (v s.F₀) (v s.R₀) f x h ∧ Gm_follows_d I false Ω σ f ∧
      ∃ ρ γ f₀ T₀ Q G E, Rk_d I (v (s.aux_params_l native 10)) ρ ∧ M.mem ρ γ ∧ M.IsOrdinal γ ∧
        It_tree_d Z Ω d Ω T₀ Q G E ∧ It_owned_d I Ω Q E ∧ It_copyable_d Z Ω d T₀ Q G E ∧
        It_critical_bound_d I γ Q E ∧
        Td_mark_history_d Z Ω C T₀ Q G E μ ∧
        let absorbed (b : M.Domain) :=
          ∃ r : Ag_branch_d Z Ω z d X Q G b (fun k => v (s.aux_params_l native k)) f,
            Generic_d _ (r.w 1) (r.w 2) (r.w 1) (fun q => M.mem q.val h) ∧ Ag_real_d Z r h x ∧
            let N' := smdl_structure_l I (R := r.W) r.target.1.2.1
            ∃ j : N.Domain → N'.Domain, Pe_d j ∧ (∀ t, Rd_entry_d (v t) (j t).val r.j) ∧
              let proj t := Tp_projection_d I Ω Ω (j (a 4)).val (j (a 5)).val (j t).val x
              let sync D := ∃ h₀, Td_sync_path_d Z Ω Y₀ F₀ D T₀ Q G E b x h₀ f₀ μ
              (proj (a 6) ∨ proj (a 7)) ∧ (proj (a 6) ↔ sync T₁) ∧ (proj (a 7) ↔ sync S₁) ∧
              ∀ C Q' G', Ic_branch_limit_d Z Ω T₀ Q G C Q' G' z W i α b →
                (proj (a 6) ↔ Tp_projection_d I Ω Ω Y F T x) ∧
                (proj (a 7) ↔ Tp_projection_d I Ω Ω Y F S x)
        (∀ b, It_wf_branch_d Z Ω Ω T₀ Q G b → absorbed b) ∧
        (∀ D, ∃ W' z' C Q' G' b, M.mem D W' ∧ Ic_at_d C z X W i z' W' α ∧
          It_wf_branch_d Z Ω Ω T₀ Q' G' b ∧ Ic_branch_limit_d Z Ω T₀ Q G C Q' G' z W i α b ∧ absorbed b)

/-- 供下游直接使用的原地面两树和完整测度池。 -/
structure Cr_absorb_measured_d (Ω Y F T S P τ χ κ H₂ Y₂ F₂ T₂ S₂ U_t : M.Domain) : Prop where
  power : M.IsPowerSetOf P Ω
  cardinal : M.IsCardinalOf I τ P
  bound : M.IsHartogsNumber I χ τ
  pair : M.IsCartesianProduct I Y₂ Ω H₂
  words : Fseq_space_d I Ω Y₂ F₂
  positive : Tree_d F₂ T₂
  negative : Tree_d F₂ S₂
  countable : M.CardinalLessOrEqual I U_t Ω
  measures : ∀ U, M.mem U U_t → ∃ n X, M.mem n Ω ∧ M.IsFunctionSpace I X n H₂ ∧
    FilterZF.Maximal_d (ℳ := M) X U ∧ Ed_complete_d χ X U
  specified : ∀ U, M.mem U U_t → ∃ n X, M.mem n Ω ∧ M.IsFunctionSpace I X n H₂ ∧
    FilterZF.Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ X U
  exactness : ∀ x, Fn0_d Ω Ω x →
    (Tp_projection_d I Ω Ω Y F T x ↔ Tp_projection_d I Ω Ω Y₂ F₂ T₂ x) ∧
    (Tp_projection_d I Ω Ω Y F S x ↔ Tp_projection_d I Ω Ω Y₂ F₂ S₂ x) ∧
    (Tp_projection_d I Ω Ω Y₂ F₂ T₂ x ↔ Td_measured_projection_d Ω H₂ Y₂ T₂ U_t x) ∧
    (Tp_projection_d I Ω Ω Y₂ F₂ S₂ x ↔ Td_measured_projection_d Ω H₂ Y₂ S₂ U_t x)

/-- 固定小滤子和 II 的策略，一次覆盖全部背景实数。
    每条共尾良基枝都吸收该实数，并给出原两棵树之一的像的实际投影。
    查询同步树和下降纤维表在选取实数前同时固定，重括号后的两棵实际树
    在同一字母表上分别给出原正负投影，并共用实际可数标签测度池。
    背景良基枝上的正负投影分别与地面精确等价。对每个实数构造这样的实际共尾枝。 -/
theorem Cr_generic_source_d.absorption_l {Ω c W P U H Y F T S κ δ : M.Domain}
    (hw : M.IsOmega Ω) (ready : Cr_generic_source_d CM hw c W P U H Y F T S κ δ) :
    ∃ P' τ χ H₂ Y₂ F₂ T₂ S₂ U_t,
      Cr_absorb_measured_d CM Ω Y F T S P' τ χ κ H₂ Y₂ F₂ T₂ S₂ U_t ∧
    ∃ α R, V_d I α W ∧ M.IsLimitOrdinal α ∧ Smem_d I c W R ∧
    ∃ X d E i, M.TransitiveSet X ∧ M.CardinalLessOrEqual I X Ω ∧
      ∃ (src : Smem_d I d X E) (cert : Zc_model_d I Ω d X E), Smap_d I Ω d c X W i ∧
      let N := smdl_structure_l I (R := E) src.1.2.1
      let native := ZFC.models_zf_l (cert.native_l I Z hw)
      ∃ a : Fin 10 → N.Domain,
        (∀ k, Rd_entry_d (a k).val ([Ω,P,U,H,Y,F,T,S,κ,δ].get k) i) ∧ (a 0).val = Ω ∧
        ∃ (p : Ag_forcing_d native (a 0) (a 8) (a 9) (a 0)) (s : Ag_system_d native p),
        ∃ h z σ C V ν, ∃ μ : Td_mark_context_m M, ∃ ξ : M.Domain, ∃ q₀ : Td_sync_tables_m M,
        ∃ n₁ H₀ Y₀ F₀ T₁ S₁ η W' z' t' L' Bad A' F' Θ β₀ e S₀ A₀ J₀ U₁ H₁ J₁ Uₑ U₂ : M.Domain, (∀ x, ¬ M.mem x z) ∧ M.MemberSubset h p.Q.val ∧
          Generic_d N p.Q p.T p.Q (fun q => M.mem q.val h) ∧ Gt_strategy_d Z false Ω s.A.val s.R₀.val σ ∧
          Td_mark_pool_d Z Ω z d X C V μ ∧ M.IsSetInjectionFromTo I ν V Ω ∧
          M.IsSetInjectionFromTo I ξ μ.Y Ω ∧
          Td_sync_tables_d Z Ω z (a 4).val (a 6).val C ν q₀ ∧
          Td_sync_tables_d Z Ω z (a 4).val (a 7).val C ν { q₀ with N := n₁ } ∧
          Td_sync_tree_d Z Ω μ q₀ H₀ Y₀ F₀ T₁ ∧ Td_sync_tree_d Z Ω μ { q₀ with N := n₁ } H₀ Y₀ F₀ S₁ ∧
          Ic_rank_budget_d Z Ω P' τ η W' ∧ Td_work_pool_d Z μ z X W i z' W' α t' L' ∧
          Td_bad_marks_d Z Ω L' Bad μ ∧ Td_bad_descents_d Z Ω L' Bad A' F' Θ μ ∧
          M.mem β₀ η ∧ Td_root_bound_d Z Ω z L' F' β₀ X W i z' W' α μ ∧
          M.IsSetInjectionFromTo I e Bad P' ∧ Td_seed_table_d Z Bad e F' Θ S₀ A₀ J₀ μ ∧
          Td_seed_alphabet_d Z Ω J₀ β₀ W' U₁ H₁ ∧
          M.IsHartogsNumber I χ τ ∧ Td_measure_pool_d Z Ω χ z L' μ.Y J₀ U₁ β₀ S₀ J₁ Uₑ U₂ ∧
          (∀ h₀, M.IsSetFunctionFromTo I h₀ Ω μ.Y → Branch_d μ.B μ.T h₀ →
            (Td_thread_complete_d Z Ω z μ.Y U₁ H₁ h₀ J₁ Uₑ ↔ ¬ M.mem h₀ Bad)) ∧
          ∃ C_f G_f P_f F_f T_f S_f j K_t G_t,
            Td_fiber_table_d Z z μ.Y J₀ U₁ H₁ β₀ μ.T J₁ Uₑ C_f G_f ∧
            M.IsCartesianProduct I P_f Y₀ U₁ ∧ Fseq_space_d I Ω P_f F_f ∧
            Td_fiber_product_d Z Ω z μ.Y Y₀ U₁ H₁ F₀ T₁ G_f J₁ Uₑ P_f F_f T_f ∧
            Td_fiber_product_d Z Ω z μ.Y Y₀ U₁ H₁ F₀ S₁ G_f J₁ Uₑ P_f F_f S_f ∧
            M.IsCartesianProduct I H₂ H₀ U₁ ∧ M.IsCartesianProduct I Y₂ Ω H₂ ∧ Fseq_space_d I Ω Y₂ F₂ ∧
            M.IsSetBijectionFromTo I j P_f Y₂ ∧
            (∀ p q, Rd_entry_d p q j ↔ M.mem p P_f ∧ ∃ x t u l r,
              KPair_d M l x t ∧ KPair_d M p l u ∧ KPair_d M r t u ∧ KPair_d M q x r) ∧
            Tr_pull_d I j F_f T₂ T_f ∧ Tr_pull_d I j F_f S₂ S_f ∧
            Tree_d F₂ T₂ ∧ Tree_d F₂ S₂ ∧
            Td_tag_measure_pool_d Z Ω z μ.Y H₀ U₁ H₂ μ.T J₁ Uₑ K_t G_t U_t ∧
          Cr_absorption_real_d CM native a Subtype.val s Ω z d X W i α Y F T S C h σ Y₀ F₀ T₁ S₁ H₂ Y₂ F₂ T₂ S₂ U_t μ := by
  obtain_dep ⟨disj,α,R,rW,lim,dst,X,d,E,i,tr,count,src,cert,map,a,images,weq,hwN,wκ,κδ,woodin,space,order,pair,
    words,pos,neg,cover,_,_,B,V,h,bs,ord,_,sub,gen⟩ := ready
  let N := smdl_structure_l I (R := E) src.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  let J := kp_pair_l (ZF.modelsKP native)
  have wd := woodin
  obtain_dep ⟨w,K,hw₀,above,_,strong,rank,_⟩ := wd
  have same : w = a 0 := native.1.eq_of_same_members _ _ (fun i => ⟨hw₀.2 _ hwN.1 i,hwN.2 _ hw₀.1 i⟩)
  have wδ : N.mem (a 0) (a 9) := same ▸ above
  have letters := ZF.v_ordinal_mem_l J native rank wδ
  obtain_dep ⟨o,_,ow⟩ := hwN.1.1
  have subκ := strong.1.1.transitive.memberSubset κδ
  have inf : N.IsInfiniteCardinal J (a 0) (a 9) :=
    ⟨strong.1,ZF.exists_inclusionInjection native J (strong.1.1.transitive.memberSubset wδ)⟩
  obtain ⟨P₀,power⟩ := ZF.exists_powerSet native (a 9)
  have members x : M.mem x P₀.val ↔ M.mem x X ∧ Rd_entry_d x P₀.val E := by
    refine ⟨fun hx => ?_,fun hx => ((src.2 x P₀.val).mp hx.2).2.2⟩
    have h := tr P₀.val P₀.property x hx
    exact ⟨h,(src.2 x P₀.val).mpr ⟨h,P₀.property,hx⟩⟩
  have pc : Pc_count_d I Ω X E (a 9).val := by
    obtain_dep ⟨k,ki⟩ := count
    obtain_dep ⟨l,li⟩ := ZF.exists_inclusionInjection Z I (tr P₀.val P₀.property)
    exact pc_count_l Z src.1.2.1 (a 9) P₀ power members (ZF.exists_compositionInjection Z I li ki)
  obtain_dep ⟨p,s,_,_,_,_,_,_,_,_,z,σ,C,V₀,μ,empty,strategy,pool,κD,κγ,_,plays⟩ :=
    ag_strategy_l CM hw cert src tr hwN woodin rank letters ⟨o,ow⟩ κδ pc
  have κord := image_ordinal_l Subtype.val (fun _ _ e => Subtype.ext e) (smem_full_l I src tr) native.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP Z)) (strong.1.1.mem κδ)
  have oκ := map.ordinal_l Z hw tr (v_transitive_l I rW) src dst (images 8) κord
  obtain ⟨ν,number⟩ := (pool.history.countable count).2
  obtain ⟨ξ,marks⟩ := pool.countable count
  have sm : p.Q = B := native.1.eq_of_same_members _ _ (fun t => (p.small_space t).trans (bs t).symm)
  have bg : p.P = a 1 := native.1.eq_of_same_members _ _ (fun t => (p.big_space t).trans (space t).symm)
  have ord₀ q r : Entry_d N q r V ↔ Entry_d N q r p.T :=
    (ord q r).trans (sm ▸ (p.small_edges q r).symm)
  have ord₁ q r : Entry_d N q r (a 2) ↔ Entry_d N q r p.U :=
    (order q r).trans (bg ▸ (p.big_edges q r).symm)
  have smallG : Generic_d N p.Q p.T p.Q (fun q => M.mem q.val h) :=
    (generic_order_l (fun q r _ _ => ord₀ q r) _).mp (sm.symm ▸ gen)
  have cv : Cr_force_cover_d p.P p.U (a 0) (a 4) (a 5) (a 6) (a 7) :=
    cr_cover_order_l native (fun q r _ _ => ord₁ q r) (bg.symm ▸ cover)
  have subH : M.MemberSubset h p.Q.val := sm.symm ▸ sub
  obtain_dep ⟨q₀,n₁,H₀,Y₀,F₀,T₁,S₁,tables₀,tables₁,sync₀,sync₁⟩ :=
    (td_finite_tables_l Z hw (pool.history.countable count).1).trees_l Z (o := z) (A := (a 4).val)
      (ν := ν) hw μ (a 6).val (a 7).val
  obtain_dep ⟨P',τ,η,W₀,z₀,t₀,L₀,budget,work⟩ :=
    pool.rank_work_l Z CM hw src.1 dst map rW lim
  have lf := work.pool.elim fun _ ⟨_,_,_,_,_,table⟩ => table.function.1
  obtain_dep ⟨Bad,bad⟩ := td_bad_mark_set_l Z hw (pool.time ▸ pool.tree) lf
  obtain_dep ⟨A',F',Θ,descent⟩ := bad.descents_l Z CM pool hw work empty budget.regular budget.omega budget.rank
  obtain ⟨e₀,numberBad⟩ := bad.real_codes_l Z hw (pool.countable count) budget.power
  obtain ⟨r₀,continuum⟩ := budget.cardinal.2.symm Z I
  have smallBad := ZF.exists_compositionInjection Z I numberBad continuum.1
  obtain_dep ⟨β₀,βη,rootBound⟩ := descent.root_bound_l Z CM bad pool hw work empty
    budget.regular budget.omega budget.rank budget.continuum_lt smallBad
  obtain_dep ⟨S₀,A₀,J₀,seeds⟩ := descent.seed_table_l Z CM bad pool work empty numberBad
  obtain_dep ⟨U₁,H₁,letters⟩ := seeds.support_l Z hw numberBad budget.rank
    budget.regular.isLimitOrdinal budget.omega budget.power βη
  obtain ⟨χ,succ⟩ := ZF.exists_hartogsNumber Z I τ
  obtain_dep ⟨J₁,Uₑ,U₂,measures,measuresκ⟩ := seeds.measure_pool_l Z CM letters descent bad pool work hw count empty numberBad
    budget.power budget.cardinal succ budget.closed βη budget.rank budget.regular.isLimitOrdinal budget.omega rootBound
    κD κγ (images 8) oκ
  have reject h₀ (threads : Td_thread_complete_d Z Ω z μ.Y U₁ H₁ h₀ J₁ Uₑ) : ¬ M.mem h₀ Bad :=
    fun hb => seeds.thread_bad_l Z letters bad (pool.time ▸ pool.tree) hw empty numberBad measures hb threads
  have classify h₀ (fh : M.IsSetFunctionFromTo I h₀ Ω μ.Y) (path : Branch_d μ.B μ.T h₀) :
      Td_thread_complete_d Z Ω z μ.Y U₁ H₁ h₀ J₁ Uₑ ↔ ¬ M.mem h₀ Bad := by
    refine ⟨reject h₀,fun clean => ?_⟩
    obtain_dep ⟨f,B,U,C,Q',G',tree,_,trace,hist,root,cut⟩ := pool.marked_run_l Z CM work empty fh path
    have good : It_wf_branch_d Z Ω Ω (U 0) Q' G' B :=
      Classical.byContradiction (fun no => clean ((bad.bad fh path trace cut hist.diagram).mpr no))
    exact seeds.thread_complete_l Z CM letters descent bad pool work empty numberBad budget succ βη rootBound
      measures tree hist root cut fh.1 trace good
  have mark₀ : Td_mark_tree_d Z Ω μ.F μ.L μ.Y μ.B μ.T := pool.time ▸ pool.tree
  obtain_dep ⟨C_f,G_f,fiber⟩ := seeds.fiber_table_l Z letters mark₀ hw empty measures CM
  obtain_dep ⟨P_f,pair_f⟩ := ZF.exists_cartesianProduct Z I Y₀ U₁
  obtain_dep ⟨F_f,words_f⟩ := ZF.fseq_space_exists_l I Z hw P_f
  obtain ⟨T_f,product₀⟩ := sync₀.fiber_product_l Z fiber seeds letters mark₀ hw numberBad pair_f words_f classify
  obtain ⟨S_f,product₁⟩ := sync₁.fiber_product_l Z fiber seeds letters mark₀ hw numberBad pair_f words_f classify
  obtain ⟨H₂,pH⟩ := ZF.exists_cartesianProduct Z I H₀ U₁
  obtain ⟨iω,idω⟩ := ZF.exists_identityBijection Z I Ω
  have countH : M.CardinalLessOrEqual I H₀ Ω :=
    ZF.countable_product_l I Z hw ⟨ξ,marks⟩ ⟨iω,idω.1⟩ sync₀.aux
  obtain ⟨j₀,jf⟩ := ZF.countable_fseq_l I Z hw ⟨ξ,marks⟩ mark₀.words
  obtain_dep ⟨e,ef⟩ := ZF.exists_inclusionInjection Z I mark₀.tree.1
  obtain_dep ⟨K_t,G_t,U_t,tags⟩ := td_tag_measure_pool_l Z CM hw
    (ZF.exists_compositionInjection Z I ef jf) countH pH fiber measures
  obtain ⟨Y₂,pY⟩ := ZF.exists_cartesianProduct Z I Ω H₂
  obtain ⟨F₂,w₂⟩ := ZF.fseq_space_exists_l I Z hw Y₂
  obtain_dep ⟨j,bj,graph⟩ := ZF.exists_associatedCartesianProduct_l Z I sync₀.alphabet pair_f pH pY
  obtain_dep ⟨T₂,pt,pull₀⟩ := td_fiber_tree_image_l Z words_f w₂ product₀.tree bj
  obtain_dep ⟨S₂,nt,pull₁⟩ := td_fiber_tree_image_l Z words_f w₂ product₁.tree bj
  have row u v (uv : Rd_entry_d u v j) := ((graph u v).mp uv).2
  have equiv₀ (x : M.Domain) : Tp_projection_d I Ω Ω Y₂ F₂ T₂ x ↔
      Cr_sync_thread_d Z Ω z Y₀ F₀ T₁ x U₁ H₁ J₁ Uₑ μ :=
    product₀.projection_l Z sync₀ hw pair_f words_f w₂ bj row pull₀
  have equiv₁ (x : M.Domain) : Tp_projection_d I Ω Ω Y₂ F₂ S₂ x ↔
      Cr_sync_thread_d Z Ω z Y₀ F₀ S₁ x U₁ H₁ J₁ Uₑ μ :=
    product₁.projection_l Z sync₁ hw pair_f words_f w₂ bj row pull₁
  have each : Cr_absorption_real_d CM native a Subtype.val s Ω z d X W i α Y F T S C h σ Y₀ F₀ T₁ S₁ H₂ Y₂ F₂ T₂ S₂ U_t μ := by
    intro x fx
    have f' : Fn0_d Ω (a 0).val x := weq.symm ▸ fx
    obtain_dep ⟨f,_,trace,follows,good,_⟩ := plays h x subH smallG f'
    obtain_dep ⟨ρ,γ,rk,lower,ordγ,T₀,Q,G,E₀,tree,own,copy,bound,hist,branches⟩ := good
    obtain_dep ⟨f₀,R₀,U₀,ff,run,union,eqT,eqQ,eqG,eqE⟩ := hist.origin
    subst T₀
    subst Q
    subst G
    subst E₀
    let T₀ := U₀ 0
    let Q := U₀ 1
    let G := U₀ 2
    let E₀ := U₀ 3
    have absorb (b) (wb : It_wf_branch_d Z Ω Ω T₀ Q G b) :
        ∃ r : Ag_branch_d Z Ω z d X Q G b (fun k => (s.aux_params_l native k).val) f,
          Generic_d _ (r.w 1) (r.w 2) (r.w 1) (fun q => M.mem q.val h) ∧ Ag_real_d Z r h x ∧
          let N' := smdl_structure_l I (R := r.W) r.target.1.2.1
          ∃ j : N.Domain → N'.Domain, Pe_d j ∧ (∀ t, Rd_entry_d t.val (j t).val r.j) ∧
            let proj t := Tp_projection_d I Ω Ω (j (a 4)).val (j (a 5)).val (j t).val x
            let sync D := ∃ h₀, Td_sync_path_d Z Ω Y₀ F₀ D T₀ Q G E₀ b x h₀ f₀ μ
            (proj (a 6) ∨ proj (a 7)) ∧ (proj (a 6) ↔ sync T₁) ∧ (proj (a 7) ↔ sync S₁) ∧
            ∀ C Q' G', Ic_branch_limit_d Z Ω T₀ Q G C Q' G' z W i α b →
              (proj (a 6) ↔ Tp_projection_d I Ω Ω Y F T x) ∧
              (proj (a 7) ↔ Tp_projection_d I Ω Ω Y F S x) := by
      obtain_dep ⟨r,g,real⟩ := branches b wb
      obtain_dep ⟨j,elem,read,signed⟩ := ag_signed_cover_l CM hw src cert s ⟨a 0,wκ⟩
        (ZF.exists_inclusionInjection native J subκ) inf pair cv real fx
      have read_sync (t : N.Domain) (ht : Tree_d (a 5) t) {q : Td_sync_tables_m M} {D : M.Domain}
          (tables : Td_sync_tables_d Z Ω z (a 4).val t.val C ν q) (sync : Td_sync_tree_d Z Ω μ q H₀ Y₀ F₀ D) :
          Tp_projection_d I Ω Ω (j (a 4)).val (j (a 5)).val (j t).val x ↔ ∃ h₀, Td_sync_path_d Z Ω Y₀ F₀ D T₀ Q G E₀ b x h₀ f₀ μ := by
        let N' := smdl_structure_l I (R := r.W) r.target.1.2.1
        let CN' := (cert.map_l Z hw r.target.1 r.map).native_l I Z hw
        have chart : Tp_chart_d native (a 0) (a 3) (a 4) (a 5) t := ⟨hwN,pair,words,ht⟩
        have h' := chart.map_l native (ZFC.models_zf_l CN') elem
        have eq : (j (a 0)).val = Ω := r.map.1.1.1.2 Ω _ Ω (weq ▸ read (a 0))
          (r.map.omega_l I Z hw tr r.transitive src r.target (weq ▸ (a 0).property))
        have fs : Fseq_space_d I Ω (j (a 4)).val (j (a 5)).val := by
          simpa only [eq] using (h'.external_l Z r.target r.transitive CN' (eq.symm ▸ hw)).1
        have inj : Function.Injective (Subtype.val : N'.Domain → M.Domain) := fun _ _ h => Subtype.ext h
        have tt := image_tree_l Subtype.val inj (smem_full_l I r.target r.transitive) h'.2.2.2
        have codes := it_prefix_codes_iff_l Z CM (o := z) (B := b) (A₀ := (a 4).val) (S₀ := t.val) (x := x)
          tree.diagram number (pool.history.cover_l Z tree hist.finite)
        constructor
        · intro proj
          obtain_dep ⟨K,J,code⟩ := codes.mp (proj.prefix_tests_l Z CM tree empty wb.1 r.cone r.target
            r.transitive r.leg (read (a 4)) (read t) fs)
          exact sync.path_of_run_l Z tables hw pool number ff run union wb.1
            (fn0_function_l (ZF.modelsKP Z) fx) code
        · rintro ⟨h₀,path⟩
          obtain_dep ⟨K,J,test⟩ := sync.tests_l Z CM tables hw pool number path
          exact test.projection_l Z tree empty wb.1 r.cone r.target r.transitive r.leg
            (read (a 4)) (read t) fs tt fx
      refine_pack ⟨r,g,real,j,elem,read,signed,read_sync (a 6) pos tables₀ sync₀,read_sync (a 7) neg tables₁ sync₁,?_⟩
      intro C Q' G' limit
      have hp := cr_copy_sign_l CM hw src tr cert dst rW lim map limit r.target r.transitive r.cone r.leg r.map
        elem read ⟨hwN,pair,words,pos⟩ weq (images 4) (images 5) (images 6) fx
      have hn := cr_copy_sign_l CM hw src tr cert dst rW lim map limit r.target r.transitive r.cone r.leg r.map
        elem read ⟨hwN,pair,words,neg⟩ weq (images 4) (images 5) (images 7) fx
      exact ⟨⟨hp,fun p => signed.resolve_right (fun n => disj x p (hn n))⟩,
        ⟨hn,fun n => signed.resolve_left (fun p => disj x (hp p) n)⟩⟩
    -- 先从固定的共用表取原运行的复制，再在这个复制上选良基枝。
    obtain_dep ⟨C₀,Q',G',copied,root,marked⟩ := pool.work_run_l Z CM work ff run union
    obtain_dep ⟨_,_,_,_,_,_,⟨b,good⟩,limit⟩ := copied.rank_analysis_l Z CM tree root union.levels empty budget
    have factor := limit b good
    obtain_dep ⟨_,_,_,_,_,_,_,p₀,p₁,ground⟩ := absorb b factor.1
    obtain ⟨e₀,e₁⟩ := ground C₀ Q' G' factor
    have restore {D : M.Domain} {q : Td_sync_tables_m M} (t : Td_sync_tree_d Z Ω μ q H₀ Y₀ F₀ D)
        (p : ∃ h₀, Td_sync_path_d Z Ω Y₀ F₀ D T₀ Q G E₀ b x h₀ f₀ μ) :
        Cr_sync_thread_d Z Ω z Y₀ F₀ D x U₁ H₁ J₁ Uₑ μ := by
      obtain ⟨h₀,path⟩ := p
      have row := path
      obtain_dep ⟨w,k,fw,branch,cols,trace⟩ := row
      have mark := cols.mark_branch_l Z (pool.time ▸ pool.tree) hw ((t.branch_iff_l Z hw fw).mp branch)
      have valid := ((pool.time ▸ pool.tree).branch_iff_l Z hw cols.mark).mp mark
      have cut := marked valid (fun n v => pool.input_cut_l Z cols.mark trace)
      exact_pack ⟨w,h₀,k,fw,branch,cols,
        seeds.thread_complete_l Z CM letters descent bad pool work empty numberBad budget succ βη rootBound
          measures tree copied root cut cols.mark.1 trace good⟩
    refine_pack ⟨⟨?_,?_,?_,?_⟩,f,by simpa only [weq] using trace,follows,ρ,γ,f₀,T₀,Q,G,E₀,rk,lower,ordγ,tree,own,copy,bound,hist,
      absorb,?_⟩
    · refine Iff.trans ?_ (equiv₀ x).symm
      refine ⟨fun hx => restore sync₀ (p₀.mp (e₀.mpr hx)),?_⟩
      exact cr_sync_thread_sound_l CM hw empty src tr cert dst map rW lim ⟨hwN,pair,words,pos⟩ weq
        (images 4) (images 5) (images 6) pool number tables₀ sync₀ work bad reject fx
    · refine Iff.trans ?_ (equiv₁ x).symm
      refine ⟨fun hx => restore sync₁ (p₁.mp (e₁.mpr hx)),?_⟩
      exact cr_sync_thread_sound_l CM hw empty src tr cert dst map rW lim ⟨hwN,pair,words,neg⟩ weq
        (images 4) (images 5) (images 7) pool number tables₁ sync₁ work bad reject fx
    · exact product₀.represent_l Z CM sync₀ mark₀ hw empty fiber measures tags pair_f pH pY words_f w₂
        letters.words bj graph pull₀ fx
    · exact product₁.represent_l Z CM sync₁ mark₀ hw empty fiber measures tags pair_f pH pY words_f w₂
        letters.words bj graph pull₁ fx
    · intro D
      obtain_dep ⟨_,W',z',_,C,Q',G',hD,_,_,_,_,_,root,analysis⟩ :=
        It_copyable_d.rank_copy_l (D := D) CM tree copy src.1 dst map rW lim empty
      obtain_dep ⟨_,_,_,_,_,_,⟨b,good⟩,limit⟩ := analysis
      have factor := limit b good
      exact_pack ⟨W',z',C,Q',G',b,hD,root,good,factor,absorb b factor.1⟩
  have output : Cr_absorb_measured_d CM Ω Y F T S P' τ χ κ H₂ Y₂ F₂ T₂ S₂ U_t :=
    ⟨budget.power,budget.cardinal,succ,pY,w₂,pt,nt,tags.countable,fun U hU => tags.members_l Z measures hU,
      fun U hU => tags.members_l Z measuresκ hU,fun x fx => (each x fx).1⟩
  exact_pack ⟨P',τ,χ,H₂,Y₂,F₂,T₂,S₂,U_t,output,α,R,rW,lim,dst,X,d,E,i,tr,count,src,cert,map,a,images,weq,p,s,h,z,σ,C,V₀,ν,μ,ξ,q₀,n₁,
    H₀,Y₀,F₀,T₁,S₁,η,W₀,z₀,t₀,L₀,Bad,A',F',Θ,β₀,e₀,S₀,A₀,J₀,U₁,H₁,J₁,Uₑ,U₂,empty,subH,smallG,strategy,pool,number,marks,
    tables₀,tables₁,sync₀,sync₁,budget,work,bad,descent,βη,rootBound,numberBad,seeds,letters,succ,measures,classify,
    C_f,G_f,P_f,F_f,T_f,S_f,j,K_t,G_t,fiber,pair_f,words_f,product₀,product₁,pH,pY,w₂,bj,graph,pull₀,pull₁,
    pt,nt,tags,each⟩

end YesMetaZFC.SetTheory.Stationary
