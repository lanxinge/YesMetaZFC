import YesMetaZFC.SetTheory.Pmax.Closure.WitnessDense
import YesMetaZFC.SetTheory.Pmax.Closure.ForcingOrderLR
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport

/-! # 原 L(ℝ) 中的见证稠密集与参数迹检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

variable (K : M.Models KP) in
set_predicate Cl_archive_in_d / cl_archive_in_m (D ω z c κ J a q t:19) in M using K, K.1 :=
  ⟪rt_tuple0_sat_l(rowₛ[D,t[18] ,t[17] ] ,q) ∧ (⋀ᶠ i : 19, t[i] ∈ D) ∧
    Co_strength_check0_d(t) ∧ Cl_archive_shape_d(D,ω,z,c,κ,J,a,t)⟫

/-- 迹只检查两个实际集合在指定载体上的交。 -/
set_predicate Cl_parameter_trace_d / cl_parameter_trace_m (A D A₀) in M :=
  ⟪(∀ y ∈ A₀, y ∈ A ∧ y ∈ D) ∧ (∀ y ∈ D, y ∈ A → y ∈ A₀)⟫

theorem cl_parameter_trace_iff_l {A D A₀ : M.Domain} :
    Cl_parameter_trace_d A D A₀ ↔ ∀ a, M.mem a A₀ ↔ M.mem a A ∧ M.mem a D :=
  ⟨fun h a => ⟨h.1 a,fun p => h.2 a p.2 p.1⟩,fun h => ⟨fun a => (h a).mp,fun a y x => (h a).mpr ⟨x,y⟩⟩⟩

private theorem cl_parameter_trace_delta_l {n} (A D A₀ : Term n) :
    (cl_parameter_trace_m A D A₀).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.mem ..))) (.forallMem _ (.imp (.mem ..) (.mem ..)))

variable (K : M.Models KP) in
set_predicate Cl_trace_step_d / cl_trace_step_m (A D A₀ j) in M using K.1 :=
  ⟪∃ A₁ ∈ D, rd_entry0_sat_l(A₀,A₁,j) ∧ Cl_parameter_trace_d(A,D,A₁)⟫

private theorem cl_trace_step_delta_l {n} (A D A₀ j : Term n) :
    (cl_trace_step_m A D A₀ j).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (cl_parameter_trace_delta_l ..))

variable (K : M.Models KP) in
/-- 对原偏序中每个合格的后继档案，参数的实际像是该末行的精确迹。 -/
set_predicate Cl_trace_cone_d / cl_trace_cone_m (ω z c κ J a B A A₀) in M using K, K.1 :=
  ⟪∀ r ∈ B, ∀ D, ∀ t : 19, Cl_archive_in_d(D,ω,z,c,κ,J,a,r,t) → Cl_trace_step_d(A,t[12] ,A₀,t[14] )⟫

attribute [local simp] co_witness_m_freeClosed
set_predicate_rule cl_witness_check := co_witness_sat_l

variable (K : M.Models KP) (ψ : Co_matrix_m 2) in
/-- 新条件的实数迹、见证及后续档案的迹在同一次分离中核验。 -/
set_predicate Cl_witness_pick_d[ψ] / cl_witness_pick_m[ψ] (ω z c κ J a B A q x) in M using K, K.1 :=
  ⟪∃ D C S, ∃ t : 19, Cl_archive_in_d(D,ω,z,c,κ,J,a,q,t) ∧ Co_member0_d(C,D,S) ∧
    ∃ A₀ ∈ D, Cl_parameter_trace_d(A,D,A₀) ∧ cl_witness_check[ψ] (D,t[10] ,t[14] ,t[18] ,A₀,x) ∧
      Cl_trace_cone_d(ω,z,C,t[10] ,t[18] ,t[17] ,B,A,A₀)⟫

/-- 保有原判据的见证随满成员嵌入双向读取。 -/
theorem co_witness_image_l (K : M.Models KP) (k : E.Models KP)
    (e : E.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, M.mem x (e a) ↔ ∃ b, E.mem b a ∧ e b = x)
    (ψ : Co_matrix_m 2) {Y κ j J A x : E.Domain} :
    Co_witness_in_d k ψ Y κ j J A x ↔ Co_witness_in_d K ψ (e Y) (e κ) (e j) (e J) (e A) (e x) := by
  let ρ : Env E 6 := ⟨fun i => [Y,κ,j,J,A,x].get i,fun _ => Y⟩
  exact (co_witness_sat_l k ψ ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((delta0_image_l e ei ef (co_witness_delta_l ψ ..) ρ).trans (co_witness_sat_l K ψ (image_env_l e ρ) ..))

theorem cl_trace_step_image_l (K : M.Models KP) (k : E.Models KP)
    (e : E.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, M.mem x (e a) ↔ ∃ b, E.mem b a ∧ e b = x) {A D A₀ j : E.Domain} :
    Cl_trace_step_d A D A₀ j ↔ Cl_trace_step_d (e A) (e D) (e A₀) (e j) := by
  let ρ : Env E 4 := ⟨fun i => [A,D,A₀,j].get i,fun _ => A⟩
  exact (cl_trace_step_sat_l k ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((delta0_image_l e ei ef (cl_trace_step_delta_l ..) ρ).trans (cl_trace_step_sat_l K (image_env_l e ρ) ..))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "N" => InnerModel.Relative.lr_model_l Z
local_alias "L" => InnerModel.Relative.lr_model_zf_l Z
local_alias "k" => ZF.modelsKP L

/-- 从原小偏序的力迫句得到原 L(ℝ) 内的稠密集。分离只用原偏序、实数集与根参数。 -/
theorem cl_witness_dense_lr_l {ω Ω Λ V W τ Y W' ρ B R b z : M.Domain}
    {w h z₀ B₀ R₀ p A₀ x : (N).Domain}
    (d : Co_family_budget_d CM ω Ω Λ A₀.val) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (ew : w.val = ω) (eh : h.val = Ω) (ez : z₀.val = z)
    (inner : Co_pmax_poset_d L w h z₀ B₀ R₀) (outer : Co_pmax_poset_d Z ω Ω z B₀.val R₀.val)
    (P : Co_pmax_condition_d L w h z₀ p) (xP : (N).mem x P.D) (ψ : Co_matrix_m 2)
    (rank : V_d I d.η V) (bV : M.mem B V) (rV : M.mem R V)
    (oβ : M.IsOrdinal d.β) (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    (prod : M.IsCartesianProduct I Y ω B) (pow' : M.IsPowerSetOf W' Y)
    (size' : M.CardinalLessOrEqual I W' ρ) (ρβ : M.mem ρ d.β)
    (O : Cond_order_d M B R B) (hb : M.mem b B) (tn : Fin 4 → M.Domain)
    (names : ∀ i, Check_d M b ([ω,d.Q,d.F,d.Tpos].get i) (tn i))
    (forces : Forces_d M B R B (co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ⟨tn,fun _ => B⟩ b) :
    ∃ D : (N).Domain,
      (∀ q, (N).mem q D ↔ (N).mem q B₀ ∧ Cl_witness_pick_d k ψ w z₀ P.c P.k.val P.J.val P.a.val B₀ A₀ q x) ∧
      ∀ r, Below_d N B₀ R₀ B₀ r p → ∃ q, Below_d N B₀ R₀ B₀ q r ∧ p ≠ q ∧ (N).mem q D := by
  subst ω Ω z
  let i : (N).Domain → M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ h => Subtype.ext h
  have im := lr_inclusion_full_l Z
  have mem {a b : (N).Domain} : M.mem (i a) (i b) ↔ (N).mem a b := image_member_l i ii im
  have rd := image_entry_iff_l i ii im (KP.exists_pair k) Z.1
  have outer' : Co_pmax_poset_d Z (i w) (i h) (i z₀) (i B₀) (i R₀) := outer
  obtain ⟨P'⟩ := (outer'.carrier (i p)).mp (mem.mpr ((inner.carrier p).mpr ⟨P⟩))
  obtain_dep ⟨pD,pc,_,pk,pJ,pa⟩ := co_condition_coords_image_l L CM i ii im P P'
  let η : Env N 9 := ⟨fun j => [w,z₀,P.c,P.k.val,P.J.val,P.a.val,B₀,A₀,x].get j,fun _ => p⟩
  let φ : UnarySchema 9 := {
    code := closedₛ[cl_witness_pick_m_freeClosed ψ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl] cl_witness_pick_m ψ (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) .newest (.bound 9) }
  obtain_dep ⟨D,read⟩ := ZF.separation_exists_d L φ η B₀
  have cut q := (read q).trans (and_congr_right fun _ => readₛ cl_witness_pick_sat_l k ψ (η.push q)
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest (.bound 9))
  refine ⟨D,cut,fun r rp => ?_⟩
  obtain ⟨S'⟩ := (outer'.carrier (i r)).mp (mem.mpr rp.1)
  have pr := (outer'.edges (i p) (i r) P' S').mp ((rd r p R₀).mp rp.2.2)
  obtain_dep ⟨q,Q,rq,pq,t,B₁,arc,bQ,trace,mark,all⟩ :=
    cl_witness_dense_l CM d wf hw hΩ zero P' S' pr (pD ▸ mem.mpr xP) ψ
      rank bV rV oβ pow size τβ prod pow' size' ρβ O hb tn names forces
  obtain ⟨q₀,qB,rfl⟩ := (im B₀ q).mp ((outer'.carrier q).mpr ⟨Q⟩)
  obtain ⟨Q₀⟩ := (inner.carrier q₀).mp qB
  obtain_dep ⟨qD,qc,_,qk,qJ,qa⟩ := co_condition_coords_image_l L CM i ii im Q₀ Q
  have qr := (rd q₀ r R₀).mpr ((outer'.edges (i r) (i q₀) S' Q).mpr (.inr rq))
  have ne : p ≠ q₀ := by
    rintro rfl
    exact (Co_pmax_lt_d.irrefl_l Z P') ((cl_strength_code_iff_l Z P' P' Q P').mp pq)
  have arc' : Cl_chain_archive_d (i w) (i z₀) (i P.c) (i P.k.val) (i P.J.val) (i P.a.val) (i q₀) t := by
    simpa only [pc,pk,pJ,pa] using arc
  obtain_dep ⟨t₀,ht,et⟩ := cl_chain_archive_pull_l K k i ii im arc'
  obtain_dep ⟨D₀,tag,inside,cert,shape⟩ := ht
  obtain_dep ⟨_,row⟩ := P'.row_l Z wf hw
  have ⟨_,tk,ta,tJ,_⟩ := cl_chain_archive_read_l Z hw P' Q row arc
  have eκ : i (t₀ 10) = i Q₀.k.val := (et 10).trans (tk.trans qk.symm)
  have ea : i (t₀ 17) = i Q₀.a.val := (et 17).trans (ta.trans qa.symm)
  have eJ : i (t₀ 18) = i Q₀.J.val := (et 18).trans (tJ.trans qJ.symm)
  have tt : D₀ = Q₀.D := congrFun (rt_tuple_inj_l (ii ea ▸ ii eJ ▸ tag) Q₀.code) 0
  subst D₀
  have bD : M.mem B₁ (i Q₀.D) := qD.symm ▸ bQ
  obtain ⟨A₁,aD,rfl⟩ := (im Q₀.D B₁).mp bD
  have atrace : Cl_parameter_trace_d A₀ Q₀.D A₁ := by
    apply cl_parameter_trace_iff_l.mpr
    intro y
    exact mem.symm.trans ((trace (i y)).trans (and_congr mem (qD ▸ mem)))
  have mark' : Co_witness_in_d k ψ Q₀.D (t₀ 10) (t₀ 14) (t₀ 18) A₁ x := by
    apply (co_witness_image_l K k i ii im ψ).mpr
    simpa only [qD,et 10,et 14,et 18,tk,tJ] using mark
  have stable : Cl_trace_cone_d w z₀ Q₀.c (t₀ 10) (t₀ 18) (t₀ 17) B₀ A₀ A₁ := by
    intro s sb U u hu
    obtain ⟨U'⟩ := (outer'.carrier (i s)).mp (mem.mpr sb)
    have arc₀ : Cl_chain_archive_d w z₀ Q₀.c (t₀ 10) (t₀ 18) (t₀ 17) s u := ⟨U,hu⟩
    have up := (cl_chain_archive_image_l K k i ii im).mp arc₀
    obtain_dep ⟨A₂,sub,edge,tr⟩ := all U' (by simpa only [qc,eκ,eJ,ea,qk,qJ,qa] using up)
    exact (cl_trace_step_image_l K k i ii im).mpr ⟨A₂,sub,edge,cl_parameter_trace_iff_l.mpr tr⟩
  exact ⟨q₀,⟨qB,fun eq => KP.mem_irrefl_d k B₀ (eq ▸ qB),qr⟩,ne,(cut q₀).mpr
    ⟨qB,Q₀.D,Q₀.c,Q₀.R,t₀,⟨tag,inside,cert,shape⟩,(co_member0_iff_l k).mpr ⟨Q₀.transitive,Q₀.src⟩,
      A₁,aD,atrace,mark',stable⟩⟩

end YesMetaZFC.SetTheory.Pmax
