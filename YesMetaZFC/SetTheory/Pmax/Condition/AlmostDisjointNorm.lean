import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointFamily

/-! # 条件语言中的规范族公式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {L : Structure.{v}}

def co_ad_rc_m {n} (S s ω κ B i r : Term n) : Formula 1 n :=
  binary_pred_m (rc_value_s co_ad_step_s).schema (fun j => [S,s,ω,κ,B].get j) i r

@[simp] theorem co_ad_rc_m_freeClosed {n} (S s ω κ B i r : Term n)
    (hS : S.freeSupport = []) (hs : s.freeSupport = []) (hω : ω.freeSupport = [])
    (hκ : κ.freeSupport = []) (hB : B.freeSupport = []) (hi : i.freeSupport = []) (hr : r.freeSupport = []) :
    (co_ad_rc_m S s ω κ B i r).FreeClosed := by
  exact binary_pred_closed_l _ _ _ _
    (Fin.cases hS (Fin.cases hs (Fin.cases hω (Fin.cases hκ (Fin.cases hB (fun j => Fin.elim0 j)))))) hi hr

theorem co_ad_rc_sat_l (K : M.Models KP) {n} (ρ : Env M n) (S s ω κ B i r : Term n) :
    Formula.satisfies ρ (co_ad_rc_m S s ω κ B i r) ↔
      Rc_value_d co_ad_step_s (co_ad_step_env_l (S.eval ρ) (s.eval ρ) (ω.eval ρ) (κ.eval ρ) (B.eval ρ))
        (i.eval ρ) (r.eval ρ) := by
  rw [co_ad_rc_m,binary_pred_anchor_l (t := ω)]
  have bound : (fun j : Fin 5 => ([S,s,ω,κ,B].get j).eval ρ) =
      fun j => [S.eval ρ,s.eval ρ,ω.eval ρ,κ.eval ρ,B.eval ρ].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))
  rw [bound]
  exact rc_value_sat_l K.1 ..

variable (K : M.Models KP) in
/-- 条件内的整图证书，使用原传递种子和每一项的局部递归证书。 -/
set_predicate Co_ad_norm_d / co_ad_norm_m (ω κ a x G) in M using K, K.1 :=
  ⟪∃ S O s B F, Co_parameter_seed0_d(κ,a,x,S) ∧ Co_seed_order0_d(κ,a,x,S,O) ∧
    kpair0_sat_l(s,S,O) ∧ Co_ad_base_d(ω,B) ∧ Fn0_d(κ,F,G) ∧
    ∀ i ∈ κ, ∀ y ∈ F, rd_entry0_sat_l(i,y,G) → co_ad_rc_sat_l(S,s,ω,κ,B,i,y)⟫

private theorem co_ad_value_image_l {k : L.Models KP} {l : M.Models KP}
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, L.mem z x ∧ e z = y)
    {S s ω κ B i y : L.Domain} (h : Rc_value_d co_ad_step_s (co_ad_step_env_l S s ω κ B) i y) :
    Rc_value_d co_ad_step_s (co_ad_step_env_l (e S) (e s) (e ω) (e κ) (e B)) (e i) (e y) := by
  let ψ := rc_value_s co_ad_step_s
  let ρ := co_ad_step_env_l S s ω κ B
  obtain ⟨W,hW⟩ := (ψ.sat_l ρ i y).mp ((rc_value_sat_l k.1 ..).mpr h)
  have env : image_env_l e ρ = co_ad_step_env_l (e S) (e s) (e ω) (e κ) (e B) := by
    apply (Env.mk.injEq ..).mpr
    refine ⟨funext ?_,rfl⟩
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))))
  apply (rc_value_sat_l l.1 ..).mp
  apply (ψ.sat_l _ _ _).mpr
  refine ⟨e W,(UnarySchema.denote_iff ψ.matrix.toUnarySchema _ _).mpr ?_⟩
  have h := (UnarySchema.denote_iff ψ.matrix.toUnarySchema _ W).mp hW
  simpa only [image_env_push_l,env] using (delta0_image_l e ei ef ψ.matrix.delta0 (((ρ.push i).push y).push W)).mp h

private theorem co_ad_graph_image_l (k : L.Models KP) (l : M.Models KP)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, L.mem z x ∧ e z = y)
    {S s ω κ B F G : L.Domain} (fn : Fn0_d κ F G)
    (values : ∀ i y, Rd_entry_d i y G → Rc_value_d co_ad_step_s (co_ad_step_env_l S s ω κ B) i y) :
    Fn0_d (e κ) (e F) (e G) ∧ ∀ i, M.mem i (e κ) → ∀ y, M.mem y (e F) → Rd_entry_d i y (e G) →
      Rc_value_d co_ad_step_s (co_ad_step_env_l (e S) (e s) (e ω) (e κ) (e B)) i y := by
  let ρ : Env L 3 := ⟨fun i => [κ,F,G].get i,fun _ => G⟩
  refine ⟨(fn0_sat_l l.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((delta0_image_l e ei ef (fn0_delta_l ..) ρ).mp ((fn0_sat_l k.1 ρ ..).mpr fn)),?_⟩
  intro i iκ y yF iy
  obtain ⟨i₀,y₀,h,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei ef iy
  exact co_ad_value_image_l (k := k) (l := l) e ei ef (values i₀ y₀ h)

/-- 将原条件内的规范族证书上传到共同背景。 -/
theorem co_ad_norm_image_l (k : L.Models KP) (l : M.Models KP)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, L.mem z x ∧ e z = y)
    {ω κ a x G : L.Domain} (h : Co_ad_norm_d ω κ a x G) : Co_ad_norm_d (e ω) (e κ) (e a) (e x) (e G) := by
  obtain ⟨S,O,s,B,F,seed,order,tag,base,fn,read⟩ := h
  obtain ⟨s₀,o₀⟩ := co_seed_order_image_l e ei ef k.1 l.1 seed order
  obtain ⟨f,h⟩ := co_ad_graph_image_l k l e ei ef fn fun i y iy =>
    read i (fn.bound_l iy).1 y (fn.bound_l iy).2 iy
  exact ⟨e S,e O,e s,e B,e F,s₀,o₀,image_kpair_l e ef tag,co_ad_base_image_l k l e ei ef base,f,h⟩

/-- 从任意实际规范族证书恢复原模型内所需的几乎不交性。该读法也用于迭代后的同一证书。 -/
theorem co_ad_norm_rows_l (Z : M.Models ZF) (k : L.Models KP) (wf : WellFounded L.mem)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, L.mem z x ∧ e z = y)
    {ω κ a x G : L.Domain} (hw : L.IsOmega ω) (mw : M.IsOmega (e ω))
    (ord : L.IsOrdinal κ) (aκ : L.MemberSubset a κ) (xκ : L.MemberSubset x κ)
    (norm : Co_ad_norm_d ω κ a x G) : ∃ F, Fn0_d κ F G ∧ Co_ad_rows_d ω G := by
  let K : L.Models KPi := KPi.models_iff_l.mpr ⟨k,fun _ _ h v => wf.induction v h⟩
  obtain ⟨S,O,s,B,F,seed,order,tag,base,fn,read⟩ := norm
  obtain ⟨D,o,wo⟩ := co_seed_order_l k ord seed
  have eq := co_seed_order_unique_l k.1 o order
  have bRows := co_ad_base_rows_l Z k e ei ef hw mw base
  have bfun : L.IsSetFunction (kp_pair_l k) B := by
    obtain ⟨_,_,_,_,_,f,_,_⟩ := base
    exact (fn0_function_l k f).1
  have single := co_ad_step_unique_l K wf tag (co_parameter_seed_transitive_l ord aκ xκ seed)
    (eq ▸ wo) order.1 bfun (ω := ω) (κ := κ)
  refine ⟨F,fn,co_ad_prefix_rows_l K hw bRows ord fn single (fun i y => ⟨?_,?_⟩)⟩
  · intro iy
    have h := fn.bound_l iy
    exact ⟨h.1,read i h.1 y h.2 iy⟩
  · rintro ⟨iκ,h⟩
    obtain ⟨z,zF,iz⟩ := fn.2.1 i iκ
    have e := rc_value_unique_l K co_ad_step_s _ single (read i iκ z zF iz) h
    exact e ▸ iz

/-- 在原条件中取得实际可搬运的整图证书。 -/
theorem co_ad_norm_exists_l (Z : M.Models ZF) (wf : WellFounded M.mem) (K : L.Models KPi)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, L.mem z x ∧ e z = y)
    (sep : Sep_schema_d L) {ω κ a x S : L.Domain} (hw : L.IsOmega ω) (mw : M.IsOmega (e ω))
    (aκ : L.MemberSubset a κ) (xκ : L.MemberSubset x κ) (seed : Co_parameter_seed0_d κ a x S)
    (count : Co_constructible_omega_d (KPi.models_iff_l.mp K).1 S ω κ) :
    ∃ G, La_d S G ∧ Co_ad_norm_d ω κ a x G := by
  let E := la_model_l S K
  let l := (KPi.models_iff_l.mp K).1
  have tr := co_parameter_seed_transitive_l count.1 aκ xκ seed
  let k := la_model_kp_l S K tr
  let d : E.Domain → L.Domain := Subtype.val
  have di : Function.Injective d := fun _ _ eq => Subtype.ext eq
  have df (b : E.Domain) y : L.mem y (d b) ↔ ∃ c, E.mem c b ∧ d c = y :=
    ⟨fun h => ⟨⟨y,la_transitive_l S K tr b.property h⟩,h,rfl⟩,fun ⟨c,h,eq⟩ => eq ▸ h⟩
  obtain ⟨w,η,O,s,B,G,F,ew,eη,ord,tag,base,fn,_,_,values⟩ :=
    co_ad_family_l Z wf K e ei ef sep hw mw aκ xκ seed count
  obtain ⟨f,read⟩ := co_ad_graph_image_l k l d di df fn fun i y h => ((values i y).mp h).2
  have b := co_ad_base_image_l k l d di df base
  change Co_ad_base_d w.val B.val at b
  have ew' : d w = ω := ew
  have eη' : d η = κ := eη
  rw [ew] at b
  rw [eη'] at f
  rw [ew',eη'] at read
  exact ⟨G.val,G.property,S,O.val,s.val,B.val,F.val,seed,ord,image_kpair_l d df tag,b,f,read⟩

end YesMetaZFC.SetTheory.Pmax
