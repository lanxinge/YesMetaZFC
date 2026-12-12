import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCopyQuotient
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceDelta

/-! # 单测度规范后继的复制嵌入

用两边的坍塌图把商复制送到传递层。常值代表给出交换性，常值界上的测度迹
则把纯隶属的有界初等性提升为带测度谓词的有界初等性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
set_predicate Dj_copy_square_d / dj_copy_square_m (j i₀ i q) in M using e :=
  ⟪∀ x y z w, rd_entry0_sat_l(x,y,j) → rd_entry0_sat_l(x,z,i₀) →
    rd_entry0_sat_l(y,w,i) → rd_entry0_sat_l(z,w,q)⟫

variable (e : Extensional M) in
set_predicate Dj_succ_rep_d / dj_succ_rep_m (d Y B Y' p F) in M using e :=
  ⟪∃ r c G C T, Dj_raw_d(d,Y,B,r,c,G,p,C,T) ∧ wc_iso_sat_l(C,T,Y',F)⟫

variable (e : Extensional M) in
set_predicate Dj_succ_copy_d / dj_succ_copy_m (d Y B Y' D X U X' j q) in M using e :=
  ⟪∃ p₀ F₀ p F, Dj_succ_rep_d(d,Y,B,Y',p₀,F₀) ∧ Dj_succ_rep_d(D,X,U,X',p,F) ∧
    (∀ z ∈ q, ∃ x y, kpair_sat_l(z,x,y)) ∧
    (∀ x y, rd_entry0_sat_l(x,y,q) ↔ ∃ f g,
      Dj_real_rep_d(p₀,F₀,f,x) ∧ rd_entry0_sat_l(f,g,j) ∧ Dj_real_rep_d(p,F,g,y))⟫

/-- 代表方程唯一确定后继复制，可直接作为递归中的函数值条件。 -/
theorem Dj_succ_copy_d.unique_l (Z : M.Models ZF) {d Y B Y' D X U X' j q q' : M.Domain}
    (s : Dj_succ_copy_d d Y B Y' D X U X' j q) (t : Dj_succ_copy_d d Y B Y' D X U X' j q') : q = q' := by
  let k := ZF.modelsKP Z
  have rep {d X U Y p F q H : M.Domain} (a : Dj_succ_rep_d d X U Y p F) (b : Dj_succ_rep_d d X U Y q H) :
      p = q ∧ F = H := by
    obtain_dep ⟨_,_,_,_,_,a,ia⟩ := a
    obtain_dep ⟨_,_,_,_,_,b,ib⟩ := b
    obtain ⟨_,_,_,rfl,rfl,rfl⟩ := a.unique_l k b
    exact ⟨rfl,ia.graph_unique_l Z ib⟩
  obtain_dep ⟨p₀,F₀,p,F,s₀,s,rs,es⟩ := s
  obtain_dep ⟨q₀,H₀,q₁,H,t₀,t,rt,et⟩ := t
  obtain ⟨rfl,rfl⟩ := rep s₀ t₀
  obtain ⟨rfl,rfl⟩ := rep s t
  exact (show M.IsSetRelation (kp_pair_l k) q from rs).eq_of_pairMember_iff Z.1 rt
    (fun x y => (es x y).trans (et x y).symm)

/-- 把商之间的复制单射沿两张规范坍塌图送到传递载体。 -/
theorem dj_collapse_copy_l (Z : M.Models ZF) {C₀ R₀ Y F₀ C R X F p : M.Domain}
    (iso₀ : Wc_iso_d C₀ R₀ Y F₀) (iso : Wc_iso_d C R X F)
    (copy : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p C₀ C) :
    ∃ q, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q Y X ∧
      ∀ x y, Rd_entry_d x y q ↔ ∃ u v, Rd_entry_d u x F₀ ∧ Rd_entry_d u v p ∧ Rd_entry_d v y F := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨E,inv,readE⟩ := ZF.exists_inverseBijectionWithPairs Z I (iso₀.bijection_l k)
  have fnE := fn0_of_function_l k inv.1.1
  have fnp := fn0_of_function_l k copy.1
  obtain_dep ⟨J,cJ⟩ := cp0_exists_l k fnE fnp
  obtain_dep ⟨q,cq⟩ := cp0_exists_l k cJ.1 iso.function
  have route x y : Rd_entry_d x y q ↔
      ∃ u v, Rd_entry_d u x F₀ ∧ Rd_entry_d u v p ∧ Rd_entry_d v y F := by
    refine (cq.entry_l cJ.1 iso.function).trans ⟨?_,?_⟩
    · rintro ⟨v,xv,vy⟩
      obtain_dep ⟨u,xu,uv⟩ := (cJ.entry_l fnE fnp).mp xv
      exact ⟨u,v,(readE x u).mp xu,uv,vy⟩
    · rintro ⟨u,v,ux,uv,vy⟩
      exact ⟨v,(cJ.entry_l fnE fnp).mpr ⟨u,(readE x u).mpr ux,uv⟩,vy⟩
  refine ⟨q,⟨fn0_function_l k cq.1,?_⟩,route⟩
  intro x y z xz yz
  obtain_dep ⟨u,v,ux,uv,vz⟩ := (route x z).mp xz
  obtain_dep ⟨s,t,sy,st,tz⟩ := (route y z).mp yz
  have eu := copy.2 u s t ((iso.bijection_l k).1.2 v t z vz tz ▸ uv) st
  exact (fn0_function_l k iso₀.function).1.2 s _ _ (eu ▸ ux) sy

/-- 复制嵌入保持后继临界序数，并与两边的规范常值图交换。 -/
theorem Dj_succ_d.copy_l (Z : M.Models ZF)
    {d Y B e P V δ Y' B' i₀ D X U c A R Δ X' U' i j e' V' c' R' : M.Domain}
    (h₀ : Dj_stage_d d Y B) (h : Dj_stage_d D X U)
    (next₀ : Dj_succ_d d Y B δ Y' B' i₀) (next : Dj_succ_d D X U Δ X' U' i)
    (sy : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y B e P V)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (sy' : Spred_d (kp_pair_l (ZF.modelsKP Z)) e' Y' B' V')
    (sx' : Spred_d (kp_pair_l (ZF.modelsKP Z)) c' X' U' R')
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e V c R j sy.2.1 sx.2.1)
    (dd : Rd_entry_d d D j) :
    ∃ q, Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e' V' c' R' q sy'.1 sx'.1 ∧
      Rd_entry_d δ Δ q ∧ Dj_copy_square_d j i₀ i q ∧ Dj_succ_copy_d d Y B Y' D X U X' j q := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a,oa,hY⟩ := h₀.level
  obtain_dep ⟨b,ob,hX⟩ := h.level
  have ty := ja_value_trans_l K hY
  have tx := ja_value_trans_l K hX
  obtain_dep ⟨r₀,G₀,c₀,p₀,C₀,T₀,F₀,raw₀,iso₀,pred₀,fn₀,crit₀,const₀⟩ := next₀
  obtain_dep ⟨r,G,c₁,p,C,T,F,raw,iso,pred,fn,crit,const⟩ := next
  have m₀ := (rp_model0_iff_l k).mp raw₀.2.2.2
  have m := (rp_model0_iff_l k).mp raw.2.2.2
  obtain_dep ⟨hQ,injQ,qrep,_⟩ := raw₀.copy_l Z raw oa hY tx h₀.ultra h.ultra sy sx g dd
  obtain_dep ⟨q,inj,route⟩ := dj_collapse_copy_l Z iso₀ iso injQ
  have code : Dj_succ_copy_d d Y B Y' D X U X' j q := by
    refine ⟨p₀,F₀,p,F,⟨r₀,c₀,G₀,C₀,T₀,raw₀,iso₀⟩,⟨r,c₁,G,C,T,raw,iso⟩,inj.1.1.1,fun x y => ?_⟩
    refine (route x y).trans ⟨?_,?_⟩
    · rintro ⟨u,v,ux,uv,vy⟩
      obtain_dep ⟨f,g,fu,fg,gv⟩ := (qrep u v).mp uv
      exact ⟨f,g,⟨u,fu,ux⟩,fg,⟨v,gv,vy⟩⟩
    · rintro ⟨f,g,⟨u,fu,ux⟩,fg,v,gv,vy⟩
      exact ⟨u,v,ux,(qrep u v).mpr ⟨f,g,fu,fg,gv⟩,vy⟩
  have copies {f f' x y} (rep : Dj_real_rep_d p₀ F₀ f x) (ff : Rd_entry_d f f' j) (xy : Rd_entry_d x y q) :
      Dj_real_rep_d p F f' y := by
    obtain_dep ⟨s,fs,hsx⟩ := rep
    have fG := m₀.map.projection.input_mem_of_pairMember fs
    obtain_dep ⟨v,_,fv⟩ := m.map.projection.2.2 f' (raw₀.copy_rep_l Z raw hY tx sy.2 sx.2 g dd fG ff)
    obtain_dep ⟨z,_,vz⟩ := iso.function.2.1 v (m.map.projection.output_mem_of_pairMember fv)
    have sz := (route x z).mpr ⟨s,v,hsx,(qrep s v).mpr ⟨f,f',fs,ff,fv⟩,vz⟩
    have eq := inj.1.1.2 x z y sz xy
    exact ⟨v,fv,eq ▸ vz⟩
  -- 常值代表搬运后仍为对应参数的常值代表。
  have square : Dj_copy_square_d j i₀ i q := by
    intro x y z w xy xz yw
    obtain_dep ⟨s,⟨f,fs,point⟩,sz⟩ := ((const₀ x z).mp xz).2
    have fG := m₀.map.projection.input_mem_of_pairMember fs
    obtain_dep ⟨f',_,ff⟩ := g.inject.1.2.2 f ((raw₀.2.2.1 f).mp fG).1
    obtain_dep ⟨v,_,fv⟩ := m.map.projection.2.2 f' (raw₀.copy_rep_l Z raw hY tx sy.2 sx.2 g dd fG ff)
    obtain_dep ⟨t,_,vt⟩ := iso.function.2.1 v (m.map.projection.output_mem_of_pairMember fv)
    let ρ (d x f : M.Domain) : Env M 3 := ⟨fun j => [d,x,f].get j,fun _ => d⟩
    let φ : Formula 1 3 := Formula.forallMem .newest (rd_entry0_m .newest (.bound 2) (.bound 3))
    have read d x f : Formula.satisfies (ρ d x f) φ ↔ ∀ u, M.mem u d → Rd_entry_d u x f := by
      simp only [φ,Formula.satisfies_forallMem_iff,rd_entry0_sat_l k.1]
      rfl
    have test := g.base_l I k sy.2 sx.2 ty tx (p := φ) (.forallMem _ (rd_entry0_delta_l ..))
      ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩ (ρ d x f) (ρ D y f')
      (Fin.cases dd (Fin.cases xy (Fin.cases ff (fun j => j.elim0))))
    have point' := (read D y f').mp (test.mp ((read d x f).mpr point))
    have yt := (const y t).mpr ⟨g.inject.1.output_mem_of_pairMember xy,v,⟨f',fv,point'⟩,vt⟩
    have eq := (fn0_function_l k fn).1.2 y t w yt yw
    exact eq ▸ (route z t).mpr ⟨s,v,sz,(qrep s v).mpr ⟨f,f',fs,ff,fv⟩,vt⟩
  have pure {n} {φ : Formula 1 n} (dp : φ.IsDelta0) (cp : φ.FreeClosed) (ρ η : Env M n)
      (rep : ∀ j, Rd_entry_d (ρ.bound j) (η.bound j) q) : Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
    have ex j := dj_real_rep_exists_l Z m₀.map iso₀ (inj.1.input_mem_of_pairMember (rep j))
    let f j := Classical.choose (ex j)
    have data j := Classical.choose_spec (ex j)
    have ex' j := g.inject.1.2.2 (f j) ((raw₀.2.2.1 (f j)).mp (data j).1).1
    let f' j := Classical.choose (ex' j)
    have ff j := (Classical.choose_spec (ex' j)).2
    exact (dj_realized_los_l Z oa hY h₀.index h₀.ultra raw₀.2.2.1 m₀ raw₀.2.1 iso₀ dp cp f ρ (fun j => (data j).2)).trans
      ((dj_holds_copy_l Z oa hY tx h₀.ultra h.ultra sy sx g dd ff φ dp cp).trans
        (dj_realized_los_l Z ob hX h.index h.ultra raw.2.2.1 m raw.2.1 iso dp cp f' η (fun j => copies (data j).2 (ff j) (rep j))).symm)
  refine ⟨q,⟨inj,?_⟩,square d D δ Δ dd crit₀ crit,square,code⟩
  intro n φ cφ dφ ρ η rep
  -- 两边的常值界及其谓词迹也是同一复制图上的参数。
  obtain_dep ⟨L,l,lY,tl,_,_,tl',ll,inside⟩ := dj_real_cofinal_l Z oa hY h₀.index h₀.ultra raw₀.2.2.1
    m₀ raw₀.2.1 iso₀ (fun j => (ρ.bound j).val) (fun j => (ρ.bound j).property)
  obtain_dep ⟨L',l'X,lL⟩ := g.inject.1.2.2 L lY
  obtain_dep ⟨l',_,lL'⟩ := (fn0_function_l k fn).2.2 L' l'X
  have ql := square L L' l l' lL ((const₀ L l).mpr ⟨lY,ll⟩) lL'
  have inside' u : M.mem (η.bound u).val l' := by
    let ξ : Env M 2 := ⟨Fin.cases (ρ.bound u).val (fun _ => l),fun _ => l⟩
    let θ : Env M 2 := ⟨Fin.cases (η.bound u).val (fun _ => l'),fun _ => l'⟩
    let p : Formula 1 2 := .mem (.bound 0) (.bound 1)
    have cp : p.FreeClosed := ⟨rfl,rfl⟩
    have test := pure (φ := p) (.mem ..) cp ξ θ (Fin.cases (rep u) (fun _ => ql))
    exact (Formula.satisfies_mem_iff θ ..).mp (test.mp ((Formula.satisfies_mem_iff ξ ..).mpr (inside u)))
  have tl'' : M.TransitiveSet l' :=
    (pure (Formula.isTransitive_delta0 (.newest : Term 1)) (Formula.isTransitive_freeClosed _ rfl)
      ⟨fun _ => l,fun _ => l⟩ ⟨fun _ => l',fun _ => l'⟩ (fun _ => ql)).mp tl'
  obtain_dep ⟨J,hJ⟩ := ra_cut_exists_l k B L
  have jY := (ja_value_closed_l K oa hY).2 L lY J hJ
  obtain_dep ⟨J',j'X,jJ⟩ := g.inject.1.2.2 J jY
  have trace {B P X L J : M.Domain} (tx : M.TransitiveSet X) (lX : M.mem L X) (cut : Ra_cut_d B X P) :
      Ra_cut_d B L J ↔ Ra_cut_d P L J := by
    rw [ra_cut_iff_l,ra_cut_iff_l]
    exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun hx =>
      (((ra_cut_iff_l.mp cut) x).trans (and_iff_right (tx L lX x hx))).symm)
  have hJ' := (trace tx l'X sx.1).mpr
    ((g.cut_l I k sy.2 sx.2 ty tx lL jJ).mp ((trace ty lY sy.1).mp hJ))
  obtain_dep ⟨v,_,jv⟩ := (fn0_function_l k fn₀).2.2 J jY
  obtain_dep ⟨v',_,jv'⟩ := (fn0_function_l k fn).2.2 J' j'X
  have qv := square J J' v v' jJ jv jv'
  obtain_dep ⟨ψ,dψ,cψ,read⟩ := pr_trace_delta_l I dφ cφ (m := n+1) Fin.succ .newest rfl
  let ρ' : Env M (n+1) := ⟨Fin.cases v (fun u => (ρ.bound u).val),fun _ => v⟩
  let η' : Env M (n+1) := ⟨Fin.cases v' (fun u => (η.bound u).val),fun _ => v'⟩
  have left := read k sy' iso₀.transitive tl' ρ ρ' (fun u => ⟨rfl,inside u⟩)
    (fun _ hx => dj_real_trace_l Z oa hY h₀.index h₀.ultra raw₀.2.2.1 m₀ raw₀.2.1 iso₀ pred₀
      ll ((const₀ J v).mp jv).2 hJ hx)
  have right := read k sx' iso.transitive tl'' η η' (fun u => ⟨rfl,inside' u⟩)
    (fun _ hx => dj_real_trace_l Z ob hX h.index h.ultra raw.2.2.1 m raw.2.1 iso pred
      ((const L' l').mp lL').2 ((const J' v').mp jv').2 hJ' hx)
  exact left.trans ((pure dψ cψ ρ' η' (Fin.cases qv rep)).trans right.symm)

/-- 沿真实目标后继得到源后继及下一张复制图，而其良基性由原商复制推出。 -/
theorem Dj_stage_d.copy_successor_l (Z : M.Models ZF)
    {d Y B e P V D X U c A R Δ X' U' i j : M.Domain}
    (h₀ : Dj_stage_d d Y B) (h : Dj_stage_d D X U) (next : Dj_succ_d D X U Δ X' U' i)
    (sy : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y B e P V)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e V c R j sy.2.1 sx.2.1)
    (dd : Rd_entry_d d D j) :
    let k := ZF.modelsKP Z
    ∃ δ Y' B' i₀ e' V' c' R' q, Dj_succ_d d Y B δ Y' B' i₀ ∧ Dj_stage_d δ Y' B' ∧
      ∃ sy' : Dj_stage_model_d (kp_pair_l k) Y' B' e' B' V',
      ∃ sx' : Dj_stage_model_d (kp_pair_l k) X' U' c' U' R',
        Spred_s0map_d (kp_pair_l k) e' V' c' R' q sy'.2.1 sx'.2.1 ∧
        Rd_entry_d δ Δ q ∧ Dj_copy_square_d j i₀ i q ∧ Dj_succ_copy_d d Y B Y' D X U X' j q := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a,oa,hY⟩ := h₀.level
  obtain_dep ⟨_,_,hX⟩ := h.level
  have tx := ja_value_trans_l K hX
  obtain_dep ⟨r₀,G₀,c₀,p₀,C₀,T₀,raw₀⟩ := dj_ultrapower_l Z oa hY h₀.index h₀.ultra.base
  have wf : Wf_rel_d C₀ T₀ := by
    obtain_dep ⟨_,_,_,_,_,_,_,raw,iso,_,_,_,_⟩ := next
    obtain_dep ⟨q,inj,_,mem⟩ := raw₀.copy_l Z raw oa hY tx h₀.ultra h.ultra sy sx g dd
    exact wf_of_map_l Z (iso.well_founded_l k) (fn0_of_function_l k inj.1)
      (fun x y u v xy xu yv => (mem x y u v xu yv).mp xy)
  obtain_dep ⟨δ,Y',B',i₀,next₀,stage₀,_⟩ := dj_succ_of_wf_l Z h₀ raw₀ wf
  have sub₀ : M.MemberSubset B' Y' := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,mark,_,_,_⟩ := next₀
    exact fun y hy => ((mark y).mp hy).1
  have sub : M.MemberSubset U' X' := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,mark,_,_,_⟩ := next
    exact fun y hy => ((mark y).mp hy).1
  have stage := (dj_succ_stage_l Z h next).1
  obtain_dep ⟨e',V',sy'⟩ := spred_exists_l I Z ⟨δ,stage₀.index⟩ sub₀
  obtain_dep ⟨c',R',sx'⟩ := spred_exists_l I Z ⟨Δ,stage.index⟩ sub
  obtain_dep ⟨q,arrow,crit,square,code⟩ := next₀.copy_l Z h₀ h next sy sx sy' sx' g dd
  exact ⟨δ,Y',B',i₀,e',V',c',R',q,next₀,stage₀,⟨⟨fun x hx => ⟨sub₀ x hx,hx⟩,fun _ _ hx => hx⟩,sy'⟩,
    ⟨⟨fun x hx => ⟨sub x hx,hx⟩,fun _ _ hx => hx⟩,sx'⟩,arrow,crit,square,code⟩

end YesMetaZFC.SetTheory.InnerModel
