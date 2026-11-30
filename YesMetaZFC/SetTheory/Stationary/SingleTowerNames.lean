import YesMetaZFC.SetTheory.Stationary.SingleTowerRead
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.SmallBound

/-! # 单塔扩张中旧值名字的同时捕获 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

private set_predicate Ct_value_task_d / ct_value_task_m (P R a b τ X n d) in M :=
  ⟪d ∈ P ∧ ((¬ cmp_sat_l(P, R, P, d, a)) ∨
    (below_sat_l(P, R, P, d, a) ∧
    (∃ x ∈ X, old_value_sat_l(P, R, P, b, τ, d, n, x))))⟫

/-- 在地面收集名字的所有旧值决定集，补入与接受条件不相容的条件。 -/
private theorem ct_value_tasks_l {ω V P R a b τ X t w : M.Domain} (O : Cond_order_d M P R P)
    (carrier : Ct_carrier_d I ω V P)
    (order : ∀ d e, Entry_d M d e R ↔ M.mem d P ∧ M.mem e P ∧ Ft_le_d d e)
    (name : Fn_name_d M P R P a t w τ) (hb : M.mem b P) (ab : Below_d M P R P a b)
    (ct : Check_d M b ω t) (cw : Check_d M b X w) :
    ∃ A F, M.IsSetFunctionFromTo I F ω A ∧
      ∀ n D, Rd_entry_d n D F → Ct_predense_d I ω V D ∧ ∀ p, M.mem p D ↔ Ct_value_task_d P R a b τ X n p := by
  obtain ⟨A,power⟩ := ZF.exists_powerSet Z P
  let ρ : Env M 6 := ⟨fun i => [P,R,a,b,τ,X].get i,fun _ => P⟩
  let φ : BinarySchema 6 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (ct_value_task_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 2) .newest)) }
  have sat n D : φ.denote ρ n D ↔ ∀ p, M.mem p D ↔ Ct_value_task_d P R a b τ X n p := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,ct_value_task_sat_l Z.1]
    rfl
  obtain ⟨F,hF,read⟩ := ZFC.uniformize_formula_l I zC φ ρ (X := ω) (Y := A) (by
    intro n _
    let η : Env M 7 := ρ.push n
    let ψ : UnarySchema 7 := {
      code := closedₛ ct_value_task_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest }
    obtain ⟨D,sep⟩ := ZF.separation_exists_d Z ψ η P
    have law p : M.mem p D ↔ Ct_value_task_d P R a b τ X n p :=
      (sep p).trans ((and_congr_right fun _ => readₛ ct_value_task_sat_l Z.1 (η.push p) ..).trans
        ⟨And.right,fun h => ⟨h.1,h⟩⟩)
    exact ⟨D,(power D).mpr (fun p hp => ((law p).mp hp).1),(sat n D).mpr law⟩)
  have nz x (hx : M.mem x P) : x ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hx)
  refine ⟨A,F,hF,fun n D nD => ⟨?_,(sat n D).mp (read n D nD)⟩⟩
  intro p hp
  have hpP := (carrier p).mpr hp
  have law := (sat n D).mp (read n D nD)
  classical
  by_cases hp' : Cmp_d M P R P p a
  · obtain ⟨r,rp,ra⟩ := hp'
    obtain ⟨q,qr,x,hx,value⟩ := old_value_dense_l O Z name hb ab ct cw (hF.input_mem_of_pairMember nD)
      r ⟨rp.1,rp.2.1,ra⟩
    have qa := below_trans_l O ab.1 qr ⟨rp.1,rp.2.1,ra⟩
    have qp := below_trans_l O hpP qr rp
    have cq := (carrier q).mp qr.1
    obtain ⟨_,U,_,union,_⟩ := cq.1
    exact ⟨q,(law q).mpr ⟨qr.1,Or.inr ⟨qa,x,hx,value⟩⟩,cq,q,cq,((order q p).mp qp.2.2).2.2,ft_le_refl_l union⟩
  · obtain ⟨_,U,_,union,_⟩ := hp.1
    exact ⟨p,(law p).mpr ⟨hpP,Or.inl hp'⟩,hp,p,hp,ft_le_refl_l union,ft_le_refl_l union⟩

private set_predicate ct_row_value_native_d / ct_row_value_m (P R a b τ o h i x) in M satisfies ct_row_value_native_sat_l :=
  ⟪∃ p,
    rd_entry0_sat_l(i, p, h) ∧ (old_value_sat_l(P, R, P, b, τ, p, i, x) ∨
    ((¬ cmp_sat_l(P, R, P, p, a)) ∧ Formula.satisfies_extensionalEq_iff_eq(x, o)))⟫

private theorem ct_row_value_sat_l (he : Extensional M) {n} (ρ : Env M n) (P R a b τ o h i x : Term n) :
    Formula.satisfies ρ (ct_row_value_m P R a b τ o h i x) ↔
      ∃ p, Rd_entry_d (i.eval ρ) p (h.eval ρ) ∧
        (Old_value_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) (b.eval ρ) (τ.eval ρ) p (i.eval ρ) (x.eval ρ) ∨
          (¬ Cmp_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) p (a.eval ρ)) ∧ x.eval ρ = o.eval ρ) := by
  simp only [ct_row_value_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_disj_iff,
    Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq he,rd_entry0_sat_l he,
    old_value_sat_l he,cmp_sat_l M he,Definitional.Term.eval_weaken]
  rfl

/-- ST12 的求值行。地面图在捕获点上逐项读出名字的旧值；对原泛型中已接受的
    任一实际坐标，某个同一泛型的加强使每一点都读出该坐标。 -/
theorem ct_named_rows_l {ω δ V P R X : M.Domain} (hw : M.IsOmega ω)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d b c)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    {y : (extension_l M Z P R P G).Domain} (fy : Fn0_d (e ω) (e X) y) :
    ∃ (B : M.Domain) (r : Ft_rep_m I G), M.IsFunctionSpace I B ω X ∧ M.IsSetFunctionFromTo I r.graph r.condition B ∧
      ∀ n x, Rd_entry_d (e n) (e x) y → ∃ d, G d ∧ Ft_le_d d r.condition ∧
        ∀ q, M.mem q d → ∃ h, Ft_eval_d I r q h ∧ Rd_entry_d n x h := by
  let O := ct_order_l Z carrier order
  have wd := woodin
  obtain ⟨_,_,_,_,regular,_,_,_⟩ := wd
  obtain ⟨b,bP,top⟩ := ct_top_l zC hw regular.isLimitOrdinal rank carrier order
  obtain ⟨p,gp⟩ := generic.inhabited
  have gb := generic.upward p b gp bP (top p (generic.proper p gp).1)
  obtain ⟨k,checks,_,_⟩ := check_map_l O Z generic gb
  have eq : k = e := funext fun a => (gval_check_map_l O Z generic gb k checks a (e a)).mp (ground a)
  subst k
  obtain ⟨τ,_,val⟩ := value_name_l y
  obtain ⟨a,t,w,ga,ct,cw,name⟩ := fn_name_of_value_l Z O generic gb e ground val fy
  have aP := (generic.proper a ga).1
  have ab : Below_d M P R P a b := ⟨aP,(generic.proper a ga).2,top a aP⟩
  obtain ⟨A,F,hF,tasks⟩ := ct_value_tasks_l zC O carrier order name bP ab ct cw
  obtain ⟨c,U,H,T,gc,ca,uc,space,hH,chosen,coordinates⟩ := ct_capture_read_l zC hw woodin rank carrier order generic ga hF
    (fun n D nd => (tasks n D nd).1) (fun n D b nd hb => (((tasks n D nd).2 b).mp hb).1)
  obtain ⟨i₀,_,iω⟩ := hw.1.1
  obtain ⟨v,hv,_⟩ := fy.2.1 (e i₀) ((image_member_l e ei ef).mpr iω)
  obtain ⟨o,oX,_⟩ := (ef X v).mp hv
  obtain ⟨B,bs⟩ := ZF.exists_functionSpace Z I ω X
  let φ : BinarySchema 7 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 9))
      (.forallE (.forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 3))
        (ct_row_value_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 2) (.bound 1) .newest))))) }
  let ρ : Env M 7 := ⟨fun j => [P,R,a,b,τ,o,H].get j,fun _ => o⟩
  have sat q f : φ.denote ρ q f ↔ ∃ h, Rd_entry_d q h H ∧ ∀ n x, Rd_entry_d n x f →
      ∃ d, Rd_entry_d n d h ∧ (Old_value_d M P R P b τ d n x ∨ (¬ Cmp_d M P R P d a) ∧ x = o) := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,rd_entry0_sat_l Z.1,ct_row_value_sat_l Z.1]
    rfl
  obtain ⟨g,fg,rows⟩ := ZFC.uniformize_formula_l I zC φ ρ (X := c) (Y := B) (by
    intro q hq
    obtain ⟨h,ht,qh⟩ := hH.2.2 q hq
    let η : Env M 7 := ⟨fun j => [P,R,a,b,τ,o,h].get j,fun _ => o⟩
    let ψ : BinarySchema 7 := {
      code := closedₛ ct_row_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest }
    have read n x : ψ.denote η n x ↔ ∃ d, Rd_entry_d n d h ∧
        (Old_value_d M P R P b τ d n x ∨ (¬ Cmp_d M P R P d a) ∧ x = o) := readₛ ct_row_value_sat_l Z.1 ..
    obtain ⟨f,ff,entry⟩ := ZFC.uniformize_formula_l I zC ψ η (X := ω) (Y := X) (by
      intro n hn
      obtain ⟨d,_,nd⟩ := ((space h).mp ht).2.2 n hn
      obtain ⟨D,_,nD⟩ := hF.2.2 n hn
      have dD := (chosen q h n d D qh nd nD).1
      rcases (((tasks n D nD).2 d).mp dD).2 with no | ⟨_,x,hx,old⟩
      · exact ⟨o,oX,(read n o).mpr ⟨d,nd,Or.inr ⟨no,rfl⟩⟩⟩
      · exact ⟨x,hx,(read n x).mpr ⟨d,nd,Or.inl old⟩⟩)
    exact ⟨f,(bs f).mpr ff,(sat q f).mpr ⟨h,qh,fun n x nx => (read n x).mp (entry n x nx)⟩⟩)
  let r : Ft_rep_m I G := ⟨c,U,uc,g,fg.1,fg.2.1,gc⟩
  refine ⟨B,r,bs,fg,fun n x nx => ?_⟩
  have zE := preserves_zf_l O Z generic
  have nω := (image_member_l e ei ef).mp ((fn0_function_l (ZF.modelsKP zE) fy).input_mem_of_pairMember nx)
  obtain ⟨D,_,nD⟩ := hF.2.2 n nω
  obtain ⟨d,p,gd,gp,dc,dp,pD,reads⟩ := coordinates n D nD
  obtain ⟨q,gq,qp,qa⟩ := ft_generic_common_l order generic gp ga
  have qP := (generic.proper q gq).1
  have compatible : Cmp_d M P R P p a := ⟨q,⟨qP,(generic.proper q gq).2,
    (order q p).mpr ⟨qP,(generic.proper p gp).1,qp⟩⟩,(order q a).mpr ⟨qP,aP,qa⟩⟩
  refine ⟨d,gd,dc,fun z hz => ?_⟩
  obtain ⟨q,h,qc,trace,qh,np⟩ := reads z hz
  obtain ⟨f,hf,qf⟩ := fg.2.2 q qc
  obtain ⟨h',qh',line⟩ := (sat q f).mp (rows q f qf)
  have eq := hH.1.2 q h' h qh' qh
  subst h'
  obtain ⟨v,vX,nv⟩ := ((bs f).mp hf).2.2 n nω
  obtain ⟨p',np',dec⟩ := line n v nv
  have eq := ((space h).mp (hH.output_mem_of_pairMember qh)).1.2 n p' p np' np
  subst p'
  obtain ⟨s,cs,t',ct',forced⟩ := dec.resolve_right (fun bad => bad.1 compatible)
  have ent := (rel_force_truth_l O Z generic (checks n s cs) (checks v t' ct') val).mp ⟨p,gp,forced⟩
  have eq := ei ((fn0_function_l (ZF.modelsKP zE) fy).1.2 (e n) (e v) (e x) ent nx)
  exact ⟨f,⟨q,trace,qf⟩,eq ▸ nv⟩

/-- 原始单塔商中存在读出实际名字的函数。值域可以是任意固定地面集合；
    取 X＝ω 即覆盖实际扩张中的每个实数，并逐图识别其坐标。 -/
theorem ct_named_function_l {ω δ V P R X : M.Domain} (hw : M.IsOmega ω)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d b c)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    {y : (extension_l M Z P R P G).Domain} (fy : Fn0_d (e ω) (e X) y) :
    let N := ft_structure_l Z order generic
    ∃ f : N.Domain, ∀ u v : N.Domain, Ft_image_d Z order generic ω u → Ft_image_d Z order generic X v →
      Fn0_d u v f ∧ ∀ n x p q, M.mem n ω → M.mem x X → Ft_image_d Z order generic n p →
        Ft_image_d Z order generic x q → (Rd_entry_d p q f ↔ Rd_entry_d (e n) (e x) y) := by
  let O := ct_order_l Z carrier order
  let ZE := preserves_zf_l O Z generic
  let N := ft_structure_l Z order generic
  let C := Ct_carrier_d.refines_l I carrier
  let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank C order generic)
  have points a (ga : G a) : ∃ t, M.mem t a := by
    obtain ⟨_,_,_,_,s⟩ := C.valid a (generic.proper a ga).1
    exact s.2.2.1
  obtain ⟨B,r,space,fg,reads⟩ := ct_named_rows_l zC hw woodin rank carrier order generic e ei ef ground fy
  let f := ft_class_l Z order generic r
  have transport {m : Nat} (φ : Formula 1 m) (closed : φ.FreeClosed) (ρ : Env N m)
      (s : Fin m → Ft_rep_m I G) (hosts : ∀ i, ρ.bound i = ft_class_l Z order generic (s i))
      {a} (ga : G a) (below : Ft_cover_d Z a s)
      (truth : ∀ q, M.mem q a → ∃ w : Fin m → M.Domain, (∀ i, Ft_eval_d I (s i) q (w i)) ∧
        Formula.satisfies (⟨w,fun _ => ω⟩ : Env M m) φ) : Formula.satisfies ρ φ := by
    apply (source_core_sat_l φ ρ).mp
    apply (ft_los_l zC hw rank C order generic _ (source_core_closed_l φ closed) s ρ hosts ω).mpr
    exact ⟨a,ga,below,fun q hq => (truth q hq).imp fun w h => ⟨h.1,(source_core_sat_l φ _).mpr h.2⟩⟩
  refine ⟨f,fun u v iu iv => ?_⟩
  obtain ⟨r₀,c₀,sz⟩ := ft_const_on_rep_l Z r.generic r.union ω
  obtain ⟨r₁,c₁,sx⟩ := ft_const_on_rep_l Z r.generic r.union X
  have ueq := (ft_image_eq_l Z order generic points iu (show Ft_image_d Z order generic ω _ from ⟨r₀,sz,rfl⟩)).mpr rfl
  have veq := (ft_image_eq_l Z order generic points iv (show Ft_image_d Z order generic X _ from ⟨r₁,sx,rfl⟩)).mpr rfl
  let σ : Env N 3 := ⟨Fin.cases u (Fin.cases v (fun _ => f)),fun _ => f⟩
  have ff : Fn0_d u v f := by
    let φ := fn0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
    let s : Fin 3 → Ft_rep_m I G := Fin.cases r₀ (Fin.cases r₁ (fun _ => r))
    have cover : Ft_cover_d Z r.condition s :=
      Fin.cases (c₀.symm ▸ ft_le_refl_l r.union) (Fin.cases (c₁.symm ▸ ft_le_refl_l r.union) (fun _ => ft_le_refl_l r.union))
    apply (fn0_sat_l ZN.1 σ (.bound 0) (.bound 1) (.bound 2)).mp
    apply transport φ (fn0_m_freeClosed _ _ _ rfl rfl rfl) σ s (Fin.cases ueq (Fin.cases veq (fun _ => rfl))) r.generic cover
    intro q hq
    obtain ⟨h,hB,qh⟩ := fg.2.2 q hq
    let w : Fin 3 → M.Domain := Fin.cases ω (Fin.cases X (fun _ => h))
    refine ⟨w,Fin.cases (sz.eval_l Z (cover 0) hq) (Fin.cases (sx.eval_l Z (cover 1) hq)
      (fun _ => (r.eval_at_l I Z.1 hq).mpr qh)),?_⟩
    exact (fn0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr (fn0_of_function_l (ZF.modelsKP Z) ((space h).mp hB))
  have one (n x : M.Domain) (p q : N.Domain) (ip : Ft_image_d Z order generic n p) (iq : Ft_image_d Z order generic x q)
      (edge : Rd_entry_d (e n) (e x) y) : Rd_entry_d (M := N) p q f := by
    obtain ⟨a,ga,ar,hit⟩ := reads n x edge
    obtain ⟨X₀,union⟩ := KP.exists_union (ZF.modelsKP Z) a
    obtain ⟨r₀,c₀,s₀⟩ := ft_const_on_rep_l Z ga union n
    obtain ⟨r₁,c₁,s₁⟩ := ft_const_on_rep_l Z ga union x
    have ep := (ft_image_eq_l Z order generic points ip (show Ft_image_d Z order generic n _ from ⟨r₀,s₀,rfl⟩)).mpr rfl
    have eq := (ft_image_eq_l Z order generic points iq (show Ft_image_d Z order generic x _ from ⟨r₁,s₁,rfl⟩)).mpr rfl
    let φ := rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
    let ρ : Env N 3 := ⟨Fin.cases p (Fin.cases q (fun _ => f)),fun _ => f⟩
    let s : Fin 3 → Ft_rep_m I G := Fin.cases r₀ (Fin.cases r₁ (fun _ => r))
    have cover : Ft_cover_d Z a s :=
      Fin.cases (c₀.symm ▸ ft_le_refl_l union) (Fin.cases (c₁.symm ▸ ft_le_refl_l union) (fun _ => ar))
    apply (rd_entry0_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
    apply transport φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) ρ s (Fin.cases ep (Fin.cases eq (fun _ => rfl))) ga cover
    intro z hz
    obtain ⟨h,ev,nx⟩ := hit z hz
    let w : Fin 3 → M.Domain := Fin.cases n (Fin.cases x (fun _ => h))
    exact ⟨w,Fin.cases (s₀.eval_l Z (cover 0) hz) (Fin.cases (s₁.eval_l Z (cover 1) hz) (fun _ => ev)),
      (rd_entry0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr nx⟩
  refine ⟨ff,fun n x p q hn hx ip iq => ⟨fun edge => ?_,one n x p q ip iq⟩⟩
  obtain ⟨z,hz,nz⟩ := fy.2.1 (e n) ((image_member_l e ei ef).mpr hn)
  obtain ⟨w,hw,rfl⟩ := (ef X z).mp hz
  obtain ⟨t,it⟩ := ft_image_total_l Z order generic w
  have eq := (fn0_function_l (ZF.modelsKP ZN) ff).1.2 p t q (one n w p t ip it nz) edge
  have eq' := (ft_image_eq_l Z order generic points it iq).mp eq
  exact eq' ▸ nz

/-- 实际塔扩张的任意可数旧值列，若其值域在 Vδ 中，则整列的值已有同一个地面秩界。
    界来自地面求值图的实际所有坐标，包含未被泛型选中的行。 -/
theorem ct_named_bounded_l {ω δ V P R X : M.Domain} (hw : M.IsOmega ω)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d b c)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a)) (low : M.MemberSubset X V)
    {y : (extension_l M Z P R P G).Domain} (fy : Fn0_d (e ω) (e X) y) :
    ∃ κ K, M.mem κ δ ∧ V_d I κ K ∧ ∀ n x, Rd_entry_d (e n) (e x) y → M.mem x K := by
  obtain ⟨B,r,space,fg,reads⟩ := ct_named_rows_l zC hw woodin rank carrier order generic e ei ef ground fy
  obtain ⟨w,V',hw',wδ,reg,strong,_,_⟩ := woodin
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  have cV := ((carrier r.condition).mp (generic.proper r.condition r.generic).1).1.1
  obtain ⟨β,K,hβ,rK,sub⟩ := (ZF.v_unfold_l I Z rank r.condition).mp cV
  obtain ⟨μ,hμ,size⟩ := ZFC.inaccessible_level_small_l I zC hw wδ reg strong hβ rK
  obtain ⟨f,fi⟩ := size
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨ν,hν,inf,μν,wν⟩ := ZF.common_cardinal_l I Z reg.1.1 wδ hμ wδ
  obtain ⟨k,ki⟩ := μν
  obtain ⟨l,li⟩ := ZF.exists_compositionInjection Z I fi ki
  have sizeC := ZF.exists_compositionInjection Z I gi li
  obtain ⟨A,prod⟩ := ZF.exists_cartesianProduct Z I r.condition ω
  have sizeA := ZF.infinite_product_l I Z hw inf sizeC wν prod
  let ρ : Env M 1 := ⟨fun _ => r.graph,fun _ => r.graph⟩
  let φ : BinarySchema 1 := { code := closedₛ set[3] ⟪∃ z n h,
    ⌜kpair0_m⌝ₚ(⌜(.bound 1 : Term 3)⌝ₛ,z,n) ∧
    ⌜rd_entry0_m⌝ₚ(z,h,⌜(.bound 2 : Term 3)⌝ₛ) ∧ ⌜rd_entry0_m⌝ₚ(n,⌜(.newest : Term 3)⌝ₛ,h)⟫ }
  have sat p x : φ.denote ρ p x ↔ ∃ z n h, KPair_d M p z n ∧ Rd_entry_d z h r.graph ∧ Rd_entry_d n x h := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨F,fF,read⟩ := ZFC.uniformize_formula_l I zC φ ρ (X := A) (Y := V) (by
    intro p hp
    obtain ⟨z,hz,n,hn,code⟩ := (prod p).mp hp
    obtain ⟨h,hB,zh⟩ := fg.2.2 z hz
    obtain ⟨x,hX,nx⟩ := ((space h).mp hB).2.2 n hn
    exact ⟨x,low x hX,(sat p x).mpr ⟨z,n,h,code,zh,nx⟩⟩)
  obtain ⟨κ,L,hκ,rL,bound⟩ := ZF.v_small_range_l Z reg hν sizeA rank fF
  refine ⟨κ,L,hκ,rL,fun n x nx => ?_⟩
  have ZE := preserves_zf_l (ct_order_l Z carrier order) Z generic
  have hn := (image_member_l e ei ef).mp ((fn0_function_l (ZF.modelsKP ZE) fy).input_mem_of_pairMember nx)
  obtain ⟨d,gd,dr,hit⟩ := reads n x nx
  obtain ⟨_,_,_,_,stat⟩ := ((carrier d).mp (generic.proper d gd).1).1
  obtain ⟨q,hq⟩ := stat.2.2.1
  obtain ⟨h,⟨z,_,zh⟩,nx₀⟩ := hit q hq
  have hz := fg.input_mem_of_pairMember zh
  obtain ⟨p,code⟩ := (I).total z n
  obtain ⟨v,vL,pv⟩ := bound.2.2 p ((prod p).mpr ⟨z,hz,n,hn,code⟩)
  obtain ⟨z',n',h',code',zh',nv⟩ := (sat p v).mp (read p v pv)
  obtain ⟨ez,en⟩ := kpair_injective_l M code' code
  subst z' n'
  have eq := fg.1.2 z h' h zh' zh
  subst h'
  exact ((space h).mp (fg.output_mem_of_pairMember zh)).1.2 n v x nv nx₀ ▸ vL

end YesMetaZFC.SetTheory.Stationary
