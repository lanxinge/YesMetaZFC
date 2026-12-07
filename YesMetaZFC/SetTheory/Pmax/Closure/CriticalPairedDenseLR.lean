import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedExtension
import YesMetaZFC.SetTheory.Pmax.Closure.DenseHeight
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport

section _merged_0_CriticalPairedDense
/-! # 指定一对原集合后比较见证在原锥下稠密 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 对任意给定的原条件锥，先搬运原集合，再把所得比较精确写回原根的加强档案。 -/
theorem cl_paired_dense_l {ω Ω Λ m B₀ K₀ A z p r U V W : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I Ω ω)
    (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (Λm : M.mem Λ m) (meas : Measurable_d I m)
    (b₀ : Baire_d I ω B₀) (k₀ : Tc_d B₀ K₀) (la : La_d K₀ A) (sub : M.MemberSubset A B₀)
    (zero : ∀ y, ¬ M.mem y z) (P : Co_pmax_condition_d Z ω Ω z p) (R : Co_pmax_condition_d Z ω Ω z r)
    (below : p = r ∨ Co_pmax_lt_d Z P R)
    (uP : M.mem U P.D) (vP : M.mem V P.D) (wP : M.mem W P.D)
    (uκ : M.MemberSubset U P.k.val) (vp : Id_pos_d P.k.val P.J.val V)
    (wp : Id_pos_d P.k.val P.J.val W) (dis : Cl_pair_disjoint_d V W) :
    ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q, Co_pmax_lt_d Z R Q ∧
      ∃ t, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q t ∧ Cl_paired_in_d Q.D Q.k.val (t 14) U V := by
  obtain ⟨P₀,root⟩ := P.row_l Z wf hw
  have extension {r} (R : Co_pmax_condition_d Z ω Ω z r) {U V W}
      (uR : M.mem U R.D) (vR : M.mem V R.D) (wR : M.mem W R.D)
      (uκ : M.MemberSubset U R.k.val) (vp : Id_pos_d R.k.val R.J.val V)
      (wp : Id_pos_d R.k.val R.J.val W) (dis : Cl_pair_disjoint_d V W) :
      ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q, Co_pmax_lt_d Z R Q ∧
        ∃ t, Cl_chain_archive_d ω z R.c R.k.val R.J.val R.a.val q t ∧ Cl_paired_in_d Q.D Q.k.val (t 14) U V := by
    obtain_dep ⟨q,j,Q,count,at₀,mark⟩ := cl_pmax_paired_prepare_l CM hw wf hΩ hΛ wΛ cof Λm meas b₀ k₀ la sub
      zero R uR vR wR uκ vp wp dis
    have lt : Co_pmax_lt_d Z R Q := ⟨count,(co_strength_at_iff_l Z R Q).mpr ⟨j,at₀⟩⟩
    obtain_dep ⟨_,row⟩ := R.row_l Z wf hw
    obtain_dep ⟨t,arc,_⟩ := cl_strength_archive_l CM wf hw zero R Q lt
    exact_pack ⟨q,Q,lt,t,arc,(cl_chain_archive_arrow_l CM wf hw zero R Q row at₀ arc).symm ▸ mark⟩
  rcases below with rfl | pr
  · obtain_dep ⟨q,Q,lt,t,arc,mark⟩ := extension P uP vP wP uκ vp wp dis
    exact_pack ⟨q,Q,(cl_strength_code_iff_l Z P R Q Q).mp lt,t,arc,mark⟩
  obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P R pr
  obtain_dep ⟨own,_,_,jR,hist,tip,rd,tr,sm,zr,kr,zp⟩ := cl_chain_archive_read_l Z hw P R root av
  have e := hist.diagram.elementary z R.k.val (v 14) P.c P.D P.R (v 11) (v 12) (v 13) zr hist.first rd P.src.1 sm.1
  obtain_dep ⟨U',uY,uu⟩ := e.1.1.2.2 U uP
  obtain_dep ⟨V',vY,vv⟩ := e.1.1.2.2 V vP
  obtain_dep ⟨W',wY,ww⟩ := e.1.1.2.2 W wP
  have subR := R.transitive (v 12) (own 12)
  have u'κ := (e.subset_l Z hw P.transitive tr P.src sm uu kr).mp uκ
  have arch := av
  obtain_dep ⟨_,_,_,cert,_,_,vJ,_,_,_,_⟩ := arch
  obtain_dep ⟨_,_,_,_,_,_,jJ₀,_,trace₀⟩ := cert
  have trace : Co_ns_trace0_d (v 15) (v 12) R.J.val := jR ▸ trace₀
  have jJ : Rd_entry_d P.J.val (v 15) (v 14) := vJ ▸ jJ₀
  have pos {B B'} (b : Rd_entry_d B B' (v 14)) (bpos : Id_pos_d P.k.val P.J.val B) : Id_pos_d R.k.val R.J.val B' :=
    ⟨(e.subset_l Z hw P.transitive tr P.src sm b kr).mp bpos.1,fun h =>
      bpos.2 ((e.member_l I Z hw P.src sm b jJ).mpr (trace.2 B' (e.1.1.output_mem_of_pairMember b) h))⟩
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => W),fun _ => V⟩
  let η : Env M 2 := ⟨Fin.cases V' (fun _ => W'),fun _ => V'⟩
  let φ := cl_pair_disjoint_m (.bound (0 : Fin 2)) (.bound 1)
  have dis' := (cl_pair_disjoint_sat_l η ..).mp ((smap_delta_l I Z hw P.transitive tr P.src sm e φ
    (cl_pair_disjoint_m_freeClosed _ _ rfl rfl) (.forallMem _ (.neg (.mem ..))) ρ η (Fin.cases vv fun _ => ww)).mp
    ((cl_pair_disjoint_sat_l ρ ..).mpr dis))
  obtain_dep ⟨q,Q,rq,u,au,mark⟩ := extension R (subR _ uY) (subR _ vY) (subR _ wY) u'κ (pos vv vp) (pos ww wp) dis'
  have pq := co_pmax_lt_trans_l CM wf hw zero P R Q pr rq
  obtain_dep ⟨_,rrow⟩ := R.row_l Z wf hw
  obtain_dep ⟨w,aw,_⟩ := cl_strength_archive_l CM wf hw zero P Q pq
  obtain_dep ⟨⟨t,rt,restrict⟩,_,_⟩ := cl_chain_archive_join_l CM wf hw zero P R Q root rrow pr rq av au aw
  obtain_dep ⟨_,_,_,_,wh,_,_,_,_,zw,_,_⟩ := cl_chain_archive_read_l Z hw P Q root aw
  have before := ((cl_chain_archive_prefix_l CM wf hw zero P R Q root pr rq av aw _ tip.predecessor_mem).arrows z
    (hist.diagram.order.forward _ _ (hist.diagram.map_bound_l Z zr)) _).mp zr
  obtain_dep ⟨γ,γQ,π,πQ,D,dQ,U'',uQ,V'',vQ,C,cQ,cert⟩ := mark
  obtain_dep ⟨uu',vv',compare⟩ := cert
  have aU := wh.diagram.comp z R.k.val Q.k.val (v 14) t (w 14) before rt zw U U' U'' uu ((restrict U' U'').mpr ⟨uY,uu'⟩)
  have bV := wh.diagram.comp z R.k.val Q.k.val (v 14) t (w 14) before rt zw V V' V'' vv ((restrict V' V'').mpr ⟨vY,vv'⟩)
  exact_pack ⟨q,Q,rq,w,aw,γ,γQ,π,πQ,D,dQ,U'',uQ,V'',vQ,C,cQ,aU,bV,compare⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_CriticalPairedDense

section _merged_1_CriticalPairedDenseLR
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

private noncomputable def cl_paired_pick_m {d} (ω z c κ J a q U V : Term d) : Formula 1 d :=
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
    obtain_dep ⟨tag,cert,shape,mark⟩ := (sat D t).mp h
    exact ⟨t,⟨D,tag,own,cert,shape⟩,D,tag,mark⟩
  · rintro ⟨t,⟨D,tag,own,cert,shape⟩,D',tag',mark⟩
    have eq : D' = D := congrFun (rt_tuple_inj_l tag' tag) 0
    exact ⟨D,t,own,(sat D t).mpr ⟨tag,cert,shape,eq ▸ mark⟩⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp
local_alias "N" => InnerModel.Relative.lr_model_l Z
local_alias "L" => InnerModel.Relative.lr_model_zf_l Z
local_alias "k" => ZF.modelsKP L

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
  obtain_dep ⟨pD,pc,_,pk,pJ,pa⟩ := co_condition_coords_image_l L CM e ei ef P P'
  let ρ : Env N 8 := ⟨fun i => [w,z₀,P.c,P.k.val,P.J.val,P.a.val,U,V].get i,fun _ => p⟩
  let φ : UnarySchema 8 := {
    code := closedₛ[by
      simp only [cl_paired_pick_m,Definitional.Formula.FreeClosed]
      apply rt_bexists_closed_l _ _ rfl
      refine ⟨rt_tuple0_closed_l _ _ ?_ rfl,co_strength_check0_m_freeClosed _ (fun _ => rfl),
        cl_archive_shape_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl),
        cl_paired_in_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))] cl_paired_pick_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest (.bound 7) (.bound 8) }
  obtain_dep ⟨D,read⟩ := ZF.separation_exists_d L φ ρ B
  have cut q := (read q).trans (and_congr_right fun _ => readₛ cl_paired_pick_sat_l k (ρ.push q)
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest (.bound 7) (.bound 8))
  refine ⟨D,cut,fun r rp => ?_⟩
  obtain ⟨R'⟩ := (outer'.carrier (e r)).mp (mem.mpr rp.1)
  have pr := (outer'.edges (e p) (e r) P' R').mp ((rd r p R).mp rp.2.2)
  change M.MemberSubset (e U) (e P.k.val) at uκ
  change Id_pos_d (e P.k.val) (e P.J.val) (e V) at vp
  change Id_pos_d (e P.k.val) (e P.J.val) (e W) at wp
  obtain_dep ⟨q,Q,rq,t,arc,mark⟩ := cl_paired_dense_l CM hw' wf hΩ' hΛ (ew'.symm ▸ wΛ) cof Λm meas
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
  obtain_dep ⟨t₀,h₀,eq⟩ := cl_chain_archive_pull_l kp k e ei ef arc'
  have a₀ := h₀
  obtain_dep ⟨Y,tag,_,_,_⟩ := a₀
  obtain_dep ⟨_,row⟩ := P'.row_l Z wf hw'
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
end _merged_1_CriticalPairedDenseLR
