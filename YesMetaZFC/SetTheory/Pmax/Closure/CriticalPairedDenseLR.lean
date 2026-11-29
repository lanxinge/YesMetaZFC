import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedDense
import YesMetaZFC.SetTheory.Pmax.Closure.DenseHeight
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport

/-! # 在原 L(ℝ) 偏序内分离实际比较稠密集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 见证进入传递背景时，整份有界比较逐点保留。 -/
theorem cl_paired_in_image_l (K : M.Models KP) (k : E.Models KP)
    (e : E.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, M.mem x (e a) ↔ ∃ b, E.mem b a ∧ e b = x) {Y κ j A B : E.Domain} :
    Cl_paired_in_d Y κ j A B ↔ Cl_paired_in_d (e Y) (e κ) (e j) (e A) (e B) := by
  let ρ : Env E 5 := ⟨fun i => [Y,κ,j,A,B].get i,fun _ => Y⟩
  exact (cl_paired_in_sat_l k ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l e ei ef (cl_paired_in_delta_l ..) ρ).trans (cl_paired_in_sat_l K (image_env_l e ρ) ..))

private def cl_paired_pick_m {d} (ω z c κ J a q U V : Term d) : Formula 1 d :=
  let t : Fin 19 → Term (d+1+19) := fun i => .bound ⟨i.val,by omega⟩
  let lift := fun (x : Term d) => rt_lift_m 19 x.weaken
  let D : Term (d+1+19) := rt_lift_m 19 .newest
  .existsE <| rt_bexists_m 19 (.newest : Term (d+1)) <|
    .conj (rt_tuple0_m (fun i : Fin 3 => [D,t 18,t 17].get i) (lift q)) <|
    .conj (co_strength_check0_m t) <|
    .conj (cl_archive_shape_m D (lift ω) (lift z) (lift c) (lift κ) (lift J) (lift a) t)
      (cl_paired_in_m D (t 10) (t 14) (lift U) (lift V))

private theorem cl_paired_pick_sat_l (K : M.Models KP) {d} (ρ : Env M d) (ω z c κ J a q U V : Term d) :
    Formula.satisfies ρ (cl_paired_pick_m ω z c κ J a q U V) ↔
      ∃ t, Cl_chain_archive_d (ω.eval ρ) (z.eval ρ) (c.eval ρ) (κ.eval ρ) (J.eval ρ) (a.eval ρ) (q.eval ρ) t ∧
        ∃ D, Rt_tuple_d (fun i : Fin 3 => [D,t 18,t 17].get i) (q.eval ρ) ∧
          Cl_paired_in_d D (t 10) (t 14) (U.eval ρ) (V.eval ρ) := by
  simp only [cl_paired_pick_m,Formula.satisfies_exists_iff,rt_bexists_sat_l]
  have read D (t : Fin 19 → M.Domain) (i : Fin 19) :
      (Term.bound ⟨i.val,by omega⟩ : Term (d+1+19)).eval (rt_push_d (ρ.push D) 19 t) = t i :=
    rt_push_new_l (ρ.push D) t i
  have sat D (t : Fin 19 → M.Domain) :
      Formula.satisfies (rt_push_d (ρ.push D) 19 t)
        (.conj (rt_tuple0_m
          (fun i : Fin 3 => [(rt_lift_m 19 .newest : Term (d+1+19)),.bound 18,.bound 17].get i) (rt_lift_m 19 q.weaken)) <|
          .conj (co_strength_check0_m (fun i => .bound ⟨i.val,by omega⟩)) <|
          .conj (cl_archive_shape_m (rt_lift_m 19 .newest) (rt_lift_m 19 ω.weaken) (rt_lift_m 19 z.weaken)
            (rt_lift_m 19 c.weaken) (rt_lift_m 19 κ.weaken) (rt_lift_m 19 J.weaken) (rt_lift_m 19 a.weaken)
            (fun i => .bound ⟨i.val,by omega⟩))
            (cl_paired_in_m (rt_lift_m 19 .newest) (.bound 10) (.bound 14) (rt_lift_m 19 U.weaken) (rt_lift_m 19 V.weaken))) ↔
        Rt_tuple_d (fun i : Fin 3 => [D,t 18,t 17].get i) (q.eval ρ) ∧ Co_strength_check0_d t ∧
          Cl_archive_shape_d D (ω.eval ρ) (z.eval ρ) (c.eval ρ) (κ.eval ρ) (J.eval ρ) (a.eval ρ) t ∧
          Cl_paired_in_d D (t 10) (t 14) (U.eval ρ) (V.eval ρ) := by
    simp only [Formula.satisfies_conj_iff,rt_tuple0_sat_l K.1,co_strength_check0_sat_l K,cl_archive_shape_sat_l K,
      cl_paired_in_sat_l K,rt_lift_eval_l,Definitional.Term.eval_newest,Definitional.Term.eval_weaken,read]
    have eq : (fun i : Fin 3 => ([(rt_lift_m 19 .newest : Term (d+1+19)),.bound 18,.bound 17].get i).eval
        (rt_push_d (ρ.push D) 19 t)) = fun i => [D,t 18,t 17].get i := by
      funext i
      exact Fin.cases (by simp) (Fin.cases (read D t 18) (Fin.cases (read D t 17) (fun i => Fin.elim0 i))) i
    exact and_congr (eq ▸ Iff.rfl) Iff.rfl
  constructor
  · rintro ⟨D,t,own,h⟩
    obtain ⟨tag,cert,shape,mark⟩ := (sat D t).mp h
    exact ⟨t,⟨D,tag,own,cert,shape⟩,D,tag,mark⟩
  · rintro ⟨t,⟨D,tag,own,cert,shape⟩,D',tag',mark⟩
    have eq : D' = D := congrFun (rt_tuple_inj_l tag' tag) 0
    exact ⟨D,t,own,(sat D t).mpr ⟨tag,cert,shape,eq ▸ mark⟩⟩

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp
local notation "N" => InnerModel.Relative.lr_model_l Z
local notation "L" => InnerModel.Relative.lr_model_zf_l Z
local notation "k" => ZF.modelsKP L

/-- 原偏序中的实际稠密集只用旧根坐标及指定集合定义。 -/
theorem cl_paired_dense_lr_l {ω Ω Λ m B₀ K₀ A z : M.Domain} {w h z₀ B R p U V W : (N).Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I Ω ω)
    (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (Λm : M.mem Λ m) (meas : Measurable_d I m)
    (b₀ : Baire_d I ω B₀) (k₀ : Tc_d B₀ K₀) (la : La_d K₀ A) (sub : M.MemberSubset A B₀)
    (zero : ∀ y, ¬ M.mem y z) (ew : w.val = ω) (eh : h.val = Ω) (ez : z₀.val = z)
    (inner : Co_pmax_poset_d L w h z₀ B R) (outer : Co_pmax_poset_d Z ω Ω z B.val R.val)
    (P : Co_pmax_condition_d L w h z₀ p)
    (uP : (N).mem U P.D) (vP : (N).mem V P.D) (wP : (N).mem W P.D)
    (uκ : M.MemberSubset U.val P.k.val.val) (vp : Id_pos_d P.k.val.val P.J.val.val V.val)
    (wp : Id_pos_d P.k.val.val P.J.val.val W.val) (dis : Cl_pair_disjoint_d V.val W.val) :
    ∃ D : (N).Domain,
      (∀ q, (N).mem q D ↔ (N).mem q B ∧ ∃ t, Cl_chain_archive_d w z₀ P.c P.k.val P.J.val P.a.val q t ∧
        ∃ Y, Rt_tuple_d (fun i : Fin 3 => [Y,t 18,t 17].get i) q ∧ Cl_paired_in_d Y (t 10) (t 14) U V) ∧
      ∀ r, Below_d N B R B r p → ∃ q, Below_d N B R B q r ∧ p ≠ q ∧ (N).mem q D := by
  let e : (N).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  have mem {a b : (N).Domain} : M.mem (e a) (e b) ↔ (N).mem a b := image_member_l e ei ef
  have rd := image_entry_iff_l e ei ef (KP.exists_pair k) Z.1
  have ew' : e w = ω := ew
  have eh' : e h = Ω := eh
  have ez' : e z₀ = z := ez
  have hw' : M.IsOmega (e w) := ew'.symm ▸ hw
  have hΩ' : M.IsHartogsNumber I (e h) (e w) := ew'.symm ▸ eh'.symm ▸ hΩ
  have zero' x : ¬ M.mem x (e z₀) := ez'.symm ▸ zero x
  have outer' : Co_pmax_poset_d Z (e w) (e h) (e z₀) (e B) (e R) := by simpa only [ew',eh',ez'] using outer
  obtain ⟨P'⟩ := (outer'.carrier (e p)).mp (mem.mpr ((inner.carrier p).mpr ⟨P⟩))
  obtain ⟨pD,pc,_,pk,pJ,pa⟩ := co_condition_coords_image_l L CM e ei ef P P'
  let ρ : Env N 8 := ⟨fun i => [w,z₀,P.c,P.k.val,P.J.val,P.a.val,U,V].get i,fun _ => p⟩
  let φ : UnarySchema 8 := {
    body := cl_paired_pick_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest (.bound 7) (.bound 8)
    freeClosed := by
      simp only [cl_paired_pick_m,Definitional.Formula.FreeClosed]
      apply rt_bexists_closed_l _ _ rfl
      refine ⟨rt_tuple0_closed_l _ _ ?_ rfl,co_strength_check0_m_freeClosed _ (fun _ => rfl),
        cl_archive_shape_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl),
        cl_paired_in_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) }
  obtain ⟨D,read⟩ := ZF.separation_exists_d L φ ρ B
  have cut q := (read q).trans (and_congr_right fun _ => cl_paired_pick_sat_l k (ρ.push q)
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest (.bound 7) (.bound 8))
  refine ⟨D,cut,fun r rp => ?_⟩
  obtain ⟨R'⟩ := (outer'.carrier (e r)).mp (mem.mpr rp.1)
  have pr := (outer'.edges (e p) (e r) P' R').mp ((rd r p R).mp rp.2.2)
  change M.MemberSubset (e U) (e P.k.val) at uκ
  change Id_pos_d (e P.k.val) (e P.J.val) (e V) at vp
  change Id_pos_d (e P.k.val) (e P.J.val) (e W) at wp
  obtain ⟨q,Q,rq,t,arc,mark⟩ := cl_paired_dense_l CM hw' wf hΩ' hΛ (ew'.symm ▸ wΛ) cof Λm meas
    (ew'.symm ▸ b₀) k₀ la sub zero' P' R' pr (pD ▸ mem.mpr uP) (pD ▸ mem.mpr vP) (pD ▸ mem.mpr wP)
    (pk ▸ uκ) (pk ▸ pJ ▸ vp) (pk ▸ pJ ▸ wp) dis
  have qb : M.mem q (e B) := (outer'.carrier q).mpr ⟨Q⟩
  obtain ⟨q₀,qB,rfl⟩ := (ef B q).mp qb
  have qr := (rd q₀ r R).mpr ((outer'.edges (e r) (e q₀) R' Q).mpr (.inr rq))
  have pq : Co_pmax_lt_d Z P' Q := by
    rcases pr with eq | strict
    · have er := ei eq
      subst r
      exact (cl_strength_code_iff_l Z R' P' Q Q).mp rq
    · exact co_pmax_lt_trans_l CM wf hw' zero' P' R' Q strict rq
  have ne : p ≠ q₀ := by
    intro eq
    subst q₀
    exact (Co_pmax_lt_d.irrefl_l Z P') ((cl_strength_code_iff_l Z P' P' Q P').mp pq)
  have arc' : Cl_chain_archive_d (e w) (e z₀) (e P.c) (e P.k.val) (e P.J.val) (e P.a.val) (e q₀) t := by
    simpa only [pc,pk,pJ,pa] using arc
  obtain ⟨t₀,h₀,eq⟩ := cl_chain_archive_pull_l kp k e ei ef arc'
  have a₀ := h₀
  obtain ⟨Y,tag,_,_,_⟩ := a₀
  obtain ⟨_,row⟩ := P'.row_l Z wf hw'
  have tκ := (cl_chain_archive_read_l Z hw' P' Q row arc).2.1
  have mtag : Rt_tuple_d (fun i : Fin 3 => [e Y,t 18,t 17].get i) (e q₀) := by
    have v := (cl_tuple_image_l Z.1 L.1 e ei ef).mp tag
    have h : (fun i : Fin 3 => e ([Y,t₀ 18,t₀ 17].get i)) = fun i => [e Y,t 18,t 17].get i := by
      funext i
      exact Fin.cases rfl (Fin.cases (eq 18) (Fin.cases (eq 17) (fun j => Fin.elim0 j))) i
    exact h ▸ v
  have yD : e Y = Q.D := congrFun (rt_tuple_inj_l mtag Q.code) 0
  have mark' : Cl_paired_in_d (e Y) (e (t₀ 10)) (e (t₀ 14)) (e U) (e V) := by
    simpa only [yD,eq 10,eq 14,tκ] using mark
  exact ⟨q₀,⟨qB,fun eq => KP.mem_irrefl_d k B (eq ▸ qB),qr⟩,ne,
    (cut q₀).mpr ⟨qB,t₀,h₀,Y,tag,(cl_paired_in_image_l kp k e ei ef).mpr mark'⟩⟩

end YesMetaZFC.SetTheory.Pmax
