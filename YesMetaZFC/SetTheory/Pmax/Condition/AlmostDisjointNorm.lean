import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointPrefix

section _merged_0_AlmostDisjointFamily
/-! # 相对构造类中的完整规范几乎不交族 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {L : Structure.{v}}

theorem co_ad_family0_delta_l {n} (ω F : Term n) : (co_ad_family0_m ω F).IsDelta0 :=
  .conj (.forallMem _ (.conj (.atom ..) (.forallMem _ (.existsMem _ (.mem ..)))))
    (.forallMem _ (.forallMem _ (.imp (.neg (.atom ..)) (.existsMem _ (.forallMem _ (.imp (.mem ..) (.mem ..)))))))

/-- 在实际相对构造类内从自然数分块开始，按原 Hartogs 条款构造整个长度 κ 的规范族。
    每一阶段的前缀由已经存在的局部递归证书收集，因而同一构造同时覆盖后继和极限。 -/
theorem co_ad_family_l (Z : M.Models ZF) (wf : WellFounded M.mem) (K : L.Models KPi)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, L.mem z x ∧ e z = y)
    (sep : Sep_schema_d L) {ω κ a x S : L.Domain} (hw : L.IsOmega ω) (mw : M.IsOmega (e ω))
    (aκ : L.MemberSubset a κ) (xκ : L.MemberSubset x κ) (seed : Co_parameter_seed0_d κ a x S)
    (count : Co_constructible_omega_d (KPi.models_iff_l.mp K).1 S ω κ) :
    let E := la_model_l S K
    ∃ w η O s B G F : E.Domain, w.val = ω ∧ η.val = κ ∧ Co_seed_order0_d κ a x S O.val ∧
      KPair_d E s ⟨S,la_seed_l S K⟩ O ∧ Co_ad_base_d w B ∧ Fn0_d η F G ∧ Co_ad_family0_d w F ∧
      (∀ i j y, Rd_entry_d i y G → Rd_entry_d j y G → i = j) ∧
      ∀ i y, Rd_entry_d i y G ↔ E.mem i η ∧ Rc_value_d co_ad_step_s
        (co_ad_step_env_l (M := E) ⟨S,la_seed_l S K⟩ s w η B) i y := by
  dsimp only
  let kp := (KPi.models_iff_l.mp K).1
  have wfL : WellFounded L.mem := Subrelation.wf
    (fun h => (image_member_l e ei ef).mpr h) (InvImage.wf e wf)
  let E := la_model_l S K
  have tr := co_parameter_seed_transitive_l count.1 aκ xκ seed
  let H := la_model_kpi_wf_l S K tr wfL
  let k := (KPi.models_iff_l.mp H).1
  let a₀ : E.Domain := ⟨S,la_seed_l S K⟩
  let η : E.Domain := ⟨κ,la_ordinal_l S K tr count.1⟩
  let a₁ : E.Domain := ⟨a,la_transitive_l S K tr a₀.property seed.2.1⟩
  let x₁ : E.Domain := ⟨x,la_transitive_l S K tr a₀.property seed.2.2.1⟩
  let d : E.Domain → L.Domain := Subtype.val
  have di : Function.Injective d := fun _ _ h => Subtype.ext h
  have df (b : E.Domain) y : L.mem y (d b) ↔ ∃ c, E.mem c b ∧ d c = y :=
    ⟨fun h => ⟨⟨y,la_transitive_l S K tr b.property h⟩,h,rfl⟩,fun ⟨c,h,eq⟩ => eq ▸ h⟩
  let z := e ∘ d
  have zi := ei.comp di
  have zf (b : E.Domain) y : M.mem y (z b) ↔ ∃ c, E.mem c b ∧ z c = y := by
    constructor
    · intro h
      obtain ⟨c,hc,rfl⟩ := (ef (d b) y).mp h
      obtain ⟨v,hv,rfl⟩ := (df b c).mp hc
      exact ⟨v,hv,rfl⟩
    · rintro ⟨c,hc,rfl⟩
      exact (ef ..).mpr ⟨d c,hc,rfl⟩
  obtain_dep ⟨w,ow,_⟩ := KPi.exists_omega_l H
  let τ : Env E 1 := ⟨fun _ => w,fun _ => w⟩
  have ew : w.val = ω := (omega0_iff_l K hw).mp
    ((omega0_sat_l kp.1 (image_env_l d τ) .newest).mp
      ((delta0_image_l d di df (omega0_delta_l .newest) τ).mp
        ((omega0_sat_l k.1 τ .newest).mpr ((omega0_iff_l H ow).mpr rfl))))
  obtain_dep ⟨B,base⟩ := co_ad_base_exists_l Z wf k z zi zf mw ow (congrArg e ew)
  have wz : M.IsOmega (z w) := by
    change M.IsOmega (e w.val)
    rw [ew]
    exact mw
  have bRows := co_ad_base_rows_l Z k z zi zf ow wz base
  have bfun : E.IsSetFunction (kp_pair_l k) B := by
    obtain_dep ⟨_,_,_,_,_,fn,_,_⟩ := base
    exact (fn0_function_l k fn).1
  let τ' : Env E 4 := ⟨fun i => [η,a₁,x₁,a₀].get i,fun _ => a₀⟩
  have oη : E.IsOrdinal η := (KP.ord0_sat_l k τ' (.bound 0)).mp
    ((delta0_image_l d di df (KP.ord0_delta_l _) τ').mpr
      ((KP.ord0_sat_l kp (image_env_l d τ') (.bound 0)).mpr count.1))
  have seed₀ : Co_parameter_seed0_d η a₁ x₁ a₀ :=
    (co_parameter_seed0_sat_l k.1 τ' (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l d di df (co_parameter_seed0_delta_l ..) τ').mpr
        ((co_parameter_seed0_sat_l kp.1 (image_env_l d τ') (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr seed))
  obtain_dep ⟨O,order,wo⟩ := co_seed_order_l k oη seed₀
  obtain_dep ⟨s,stag⟩ := (kp_pair_l k).total a₀ O
  have orderL := (co_seed_order_image_l d di df k.1 kp.1 seed₀ order).2
  let ρ := co_ad_step_env_l a₀ s w η B
  have wfE : WellFounded E.mem := InvImage.wf d wfL
  have atr : E.TransitiveSet a₀ := fun b hb c hc => tr b.val hb c.val hc
  have single := co_ad_step_unique_l H wfE stag atr wo order.1 bfun (ω := w) (κ := η)
  have assemble {α : E.Domain} (oa : E.IsOrdinal α)
      (earlier : ∀ i, E.mem i α → ∃ y, Rc_value_d co_ad_step_s ρ i y) :
      ∃ F G, Fn0_d α F G ∧ Rd_fun_d .range G G G F ∧ Co_ad_family0_d w F ∧
        (∀ i j y, Rd_entry_d i y G → Rd_entry_d j y G → i = j) ∧
        ∀ i y, Rd_entry_d i y G ↔ E.mem i α ∧ Rc_value_d co_ad_step_s ρ i y := by
    obtain_dep ⟨D,G,fn,values⟩ := rc_ord_prefix_l H co_ad_step_s ρ single earlier
    have rows := co_ad_prefix_rows_l H ow bRows oa fn single values
    obtain_dep ⟨F,ran⟩ := rd_fun_exists_l k .range G G G
    have fnF : Fn0_d α F G := fn0_of_function_l k ⟨(fn0_function_l k fn).1,(fn0_function_l k fn).2.1,fun i hi => by
      obtain_dep ⟨y,_,iy⟩ := fn.2.1 i hi
      exact ⟨y,(ran y).mpr ⟨i,iy⟩,iy⟩⟩
    obtain_dep ⟨inj,fam⟩ := co_ad_rows_range_l k ow rows (fn0_function_l k fnF).1 ran
    exact_pack ⟨F,G,fnF,ran,fam,inj,values⟩
  have total α : E.mem α η → ∃ y, Rc_value_d co_ad_step_s ρ α y := by
    induction α using wfE.induction with
    | h α ih =>
      intro hα
      have oa := oη.mem hα
      obtain_dep ⟨F,G,fn,ran,fam,inj,values⟩ := assemble oa (fun i hi => ih i hi (oη.transitive α hα i hi))
      suffices next : ∃ r, co_ad_step_s.schema.denote ρ G r by
        obtain_dep ⟨r,hr⟩ := next
        exact ⟨r,rc_ord_append_l H co_ad_step_s ρ single oa fn values hr⟩
      classical
      by_cases aw : E.mem α w
      · obtain_dep ⟨_,_,_,_,_,baseFn,_,_⟩ := base
        obtain_dep ⟨r,_,ar⟩ := baseFn.2.1 α aw
        exact ⟨r,(co_ad_step_sat_l k ..).mpr ⟨α,F,hα,oa,fn,ran,.inl ⟨aw,ar⟩⟩⟩
      · have αω : ¬ L.mem α.val ω := by
          rw [←ew]
          exact aw
        have oaL := count.1.mem hα
        have wa : L.MemberSubset ω α.val := by
          intro n hn
          rcases (hw.isOrdinal kp).trichotomy kp.1 oaL (KP.difference_exists_d kp)
              (KP.intersection_exists_d kp ω α.val) with eq | sub | sup
          · exact (eq n).mp hn
          · exact oaL.transitive ω sub n hn
          · exact (αω sup).elim
        let τ : Env E 3 := ⟨fun i => [α,F,G].get i,fun _ => G⟩
        let ν := image_env_l d τ
        have fnL := (fn0_sat_l kp.1 ν (.bound 0) (.bound 1) (.bound 2)).mp
          ((delta0_image_l d di df (fn0_delta_l ..) τ).mp ((fn0_sat_l k.1 τ ..).mpr fn))
        have seqL : L.IsSequenceOfLength (kp_pair_l kp) G.val α.val :=
          ⟨oaL,(fn0_function_l kp fnL).1,(fn0_function_l kp fnL).2.1⟩
        have injL : ∀ i j y, Rd_entry_d i y G.val → Rd_entry_d j y G.val → i = j := by
          intro i j y iy jy
          obtain_dep ⟨i₀,y₀,iy₀,rfl,rfl⟩ := image_entry_pull_l k kp.1 d di df iy
          obtain_dep ⟨j₀,u,ju,rfl,eu⟩ := image_entry_pull_l k kp.1 d di df jy
          exact congrArg d (inj i₀ j₀ y₀ iy₀ (di eu ▸ ju))
        have ranL : Rd_fun_d .range G.val G.val G.val F.val :=
          (rd_graph_sat_l kp ν .range (.bound 2) (.bound 2) (.bound 2) (.bound 1)).mp
            ((delta0_image_l d di df (rd_graph_delta_l ..) τ).mp
              ((rd_graph_sat_l k τ .range (.bound 2) (.bound 2) (.bound 2) (.bound 1)).mpr ran))
        let ξ : Env E 2 := ⟨fun i => [w,F].get i,fun _ => w⟩
        have famL : Co_ad_family0_d ω F.val := ew ▸
          (co_ad_family0_sat_l kp.1 (image_env_l d ξ) (.bound 0) (.bound 1)).mp
            ((delta0_image_l d di df (co_ad_family0_delta_l ..) ξ).mp
              ((co_ad_family0_sat_l k.1 ξ ..).mpr fam))
        obtain_dep ⟨F',c,ran',hF',hc,count',inf⟩ := co_ad_count_prefix_l K tr hw count hα wa G.property seqL injL
        have FE : F' = F.val := rd_fun_unique_l kp.1 (k := .range) (x := G.val) (y := G.val) (z := G.val) ran' ranL
        subst F'
        obtain_dep ⟨R,t,r,orel,tag,_,t₀,r₀,et,_,least⟩ :=
          co_ad_pick_countable_l K wfL sep hw count.1 aκ xκ seed hF' hc famL count' inf
        have oe := co_seed_order_unique_l kp.1 orel orderL
        have te : t₀ = s := Subtype.ext (et.trans ((kp_pair_l kp).unique (oe ▸ tag) (image_kpair_l d df stag)))
        have we : (⟨ω,la_ordinal_l S K tr (hw.isOrdinal kp)⟩ : E.Domain) = w := Subtype.ext ew.symm
        exact ⟨r₀,(co_ad_step_sat_l k ..).mpr ⟨α,F,hα,oa,fn,ran,.inr ⟨aw,we ▸ te ▸ least⟩⟩⟩
  obtain_dep ⟨F,G,fn,_,fam,inj,values⟩ := assemble oη total
  exact_pack ⟨w,η,O,s,B,G,F,ew,rfl,orderL,stag,base,fn,fam,inj,values⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_AlmostDisjointFamily

section _merged_1_AlmostDisjointNorm
/-! # 条件语言中的规范族公式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {L : Structure.{v}}

noncomputable def co_ad_rc_m {n} (S s ω κ B i r : Term n) : Formula 1 n :=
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
  obtain_dep ⟨W,hW⟩ := (ψ.sat_l ρ i y).mp ((rc_value_sat_l k.1 ..).mpr h)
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
  obtain_dep ⟨i₀,y₀,h,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei ef iy
  exact co_ad_value_image_l (k := k) (l := l) e ei ef (values i₀ y₀ h)

/-- 将原条件内的规范族证书上传到共同背景。 -/
theorem co_ad_norm_image_l (k : L.Models KP) (l : M.Models KP)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, L.mem z x ∧ e z = y)
    {ω κ a x G : L.Domain} (h : Co_ad_norm_d ω κ a x G) : Co_ad_norm_d (e ω) (e κ) (e a) (e x) (e G) := by
  obtain_dep ⟨S,O,s,B,F,seed,order,tag,base,fn,read⟩ := h
  obtain ⟨s₀,o₀⟩ := co_seed_order_image_l e ei ef k.1 l.1 seed order
  obtain_dep ⟨f,h⟩ := co_ad_graph_image_l k l e ei ef fn fun i y iy =>
    read i (fn.bound_l iy).1 y (fn.bound_l iy).2 iy
  exact_pack ⟨e S,e O,e s,e B,e F,s₀,o₀,image_kpair_l e ef tag,co_ad_base_image_l k l e ei ef base,f,h⟩

/-- 从任意实际规范族证书恢复原模型内所需的几乎不交性。该读法也用于迭代后的同一证书。 -/
theorem co_ad_norm_rows_l (Z : M.Models ZF) (k : L.Models KP) (wf : WellFounded L.mem)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ z, L.mem z x ∧ e z = y)
    {ω κ a x G : L.Domain} (hw : L.IsOmega ω) (mw : M.IsOmega (e ω))
    (ord : L.IsOrdinal κ) (aκ : L.MemberSubset a κ) (xκ : L.MemberSubset x κ)
    (norm : Co_ad_norm_d ω κ a x G) : ∃ F, Fn0_d κ F G ∧ Co_ad_rows_d ω G := by
  let K : L.Models KPi := KPi.models_iff_l.mpr ⟨k,fun _ _ h v => wf.induction v h⟩
  obtain_dep ⟨S,O,s,B,F,seed,order,tag,base,fn,read⟩ := norm
  obtain_dep ⟨D,o,wo⟩ := co_seed_order_l k ord seed
  have eq := co_seed_order_unique_l k.1 o order
  have bRows := co_ad_base_rows_l Z k e ei ef hw mw base
  have bfun : L.IsSetFunction (kp_pair_l k) B := by
    obtain_dep ⟨_,_,_,_,_,f,_,_⟩ := base
    exact (fn0_function_l k f).1
  have single := co_ad_step_unique_l K wf tag (co_parameter_seed_transitive_l ord aκ xκ seed)
    (eq ▸ wo) order.1 bfun (ω := ω) (κ := κ)
  refine ⟨F,fn,co_ad_prefix_rows_l K hw bRows ord fn single (fun i y => ⟨?_,?_⟩)⟩
  · intro iy
    have h := fn.bound_l iy
    exact ⟨h.1,read i h.1 y h.2 iy⟩
  · rintro ⟨iκ,h⟩
    obtain_dep ⟨z,zF,iz⟩ := fn.2.1 i iκ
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
  obtain_dep ⟨w,η,O,s,B,G,F,ew,eη,ord,tag,base,fn,_,_,values⟩ :=
    co_ad_family_l Z wf K e ei ef sep hw mw aκ xκ seed count
  obtain_dep ⟨f,read⟩ := co_ad_graph_image_l k l d di df fn fun i y h => ((values i y).mp h).2
  have b := co_ad_base_image_l k l d di df base
  change Co_ad_base_d w.val B.val at b
  have ew' : d w = ω := ew
  have eη' : d η = κ := eη
  rw [ew] at b
  rw [eη'] at f
  rw [ew',eη'] at read
  exact_pack ⟨G.val,G.property,S,O.val,s.val,B.val,F.val,seed,ord,image_kpair_l d df tag,b,f,read⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_AlmostDisjointNorm
