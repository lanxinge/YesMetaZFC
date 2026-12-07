import YesMetaZFC.Model.SetTheory.Multiverse.Forcing
import YesMetaZFC.Model.SetTheory.Multiverse.Generic
import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension
import YesMetaZFC.Model.SetTheory.Multiverse.DefinedClasses
import YesMetaZFC.Model.Forcing.Ground.CountableDense
import YesMetaZFC.Model.Forcing.Ground.Collapse

section _merged_0_SetExtension
/-! # 观察者内的集合力迫码与原名字商

商图的等号给出同一名字值的唯一读法，成员原子给出隶属同构。因此集合码
所表示的一步扩张，确实是脱殊复宇宙所用的那一步。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {H : Structure.{u}} {I : kpair_convention_l.Interpretation H}
  {M N : Mv_code_m I} {B R z : M.native_l.Domain} {G : H.Domain}

theorem mv_set_iso_l (Z : M.native_l.Models ZF) (O : Cond_order_d M.native_l B R z)
    (h : Mv_set_extension_d M N B R z G) :
    Mv_iso_d (extension_l M.native_l Z B R z (fun p => H.mem p.val G)) N.native_l := by
  obtain_dep ⟨g, _, q, v⟩ := h
  let U := fun p : M.native_l.Domain => H.mem p.val G
  let E := extension_l M.native_l Z B R z U
  let read (x : E.Domain) (y : N.native_l.Domain) := ∃ t : {t // Name_d M.native_l B t},
    Qval_d M.native_l B R z U t.val x ∧ H.PairMember I t.val.val y.val q
  have total (x : E.Domain) : ∃ y, read x y := by
    obtain_dep ⟨t, ht, tx⟩ := value_name_l x
    obtain_dep ⟨y, ty⟩ := v.total ⟨t, ht⟩
    exact ⟨y, ⟨t, ht⟩, tx, ty⟩
  have atoms {x x' : E.Domain} {y y' : N.native_l.Domain} (a : read x y) (b : read x' y') :
      (y = y' ↔ x = x') ∧ (N.native_l.mem y y' ↔ E.mem x x') := by
    obtain_dep ⟨s, sx, sy⟩ := a
    obtain_dep ⟨t, tx, ty⟩ := b
    obtain_dep ⟨eq, mem⟩ := v.atoms s t y y' sy ty
    exact ⟨eq.trans (qval_eq_l O Z g sx tx), mem.trans (qval_mem_forcing_l O Z g sx tx)⟩
  obtain_dep ⟨j, hj⟩ := Classical.axiomOfChoice total
  refine ⟨j, fun x y => (atoms (hj x) (hj y)).2.symm, fun {x y} => (atoms (hj x) (hj y)).1.mp,
    fun y => ?_, fun a => a.elim⟩
  obtain_dep ⟨t, ty⟩ := v.onto y
  obtain_dep ⟨x, tx⟩ := name_value_l (R := R) (z := z) (U := U) t.property
  exact ⟨x, (atoms (hj x) (show read x y from ⟨t, tx, ty⟩)).1.mpr rfl⟩

theorem gm_coded_step_l (m : M.native_l.Models ZFC) (n : N.native_l.Models ZFC)
    (O : Cond_order_d M.native_l B R z) (h : Mv_set_extension_d M N B R z G) :
    Gm_step_d ⟨M.native_l, m⟩ ⟨N.native_l, n⟩ :=
  ⟨B, R, z, _, O, h.1, mv_set_iso_l (ZFC.models_zf_l m) O h⟩

/-- 将传递集合世界上已有的背景名字商直接构造成一个扩张世界码。 -/
theorem mv_transitive_extension_l (Z : H.Models ZF) {W : Mv_code_m (kp_pair_l (ZF.modelsKP Z))}
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) W.code W.carrier W.rel) (tr : H.TransitiveSet W.carrier)
    (T : W.native_l.Models ZF) {D L o : W.native_l.Domain} {G : H.Domain}
    (O : Cond_order_d W.native_l D L o) (hg : Gset_d D.val L.val o.val W.carrier G) :
    ∃ K, Mv_set_extension_d W K D L o G := by
  let J := kp_pair_l (ZF.modelsKP Z)
  let U := fun p : W.native_l.Domain => H.mem p.val G
  obtain_dep ⟨sub, gen⟩ := (src.generic_code_l J Z.1 tr (ZF.modelsKP T) D L o G).mp hg
  obtain_dep ⟨A, q, C, S, Q⟩ := bg_quotient_l Z src tr T O hg
  obtain_dep ⟨t, ht⟩ := zf_name_exists_l (B := D) T
  obtain_dep ⟨a, ha, _⟩ := Q.function.2.1 t.val ((Q.names t).mpr ht)
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let ρ : Env H 1 := ⟨fun _ => S, fun _ => S⟩
  have rd x y : φ.denote ρ x y ↔ Rd_entry_d x y S := by
    simp only [φ, schema_eval, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨c, R', code, edges⟩ := smdl_exists_l J Z φ ρ ⟨a, ha⟩
  let K : Mv_code_m J := ⟨c, C, R', code⟩
  refine_pack ⟨K, gen, fun x hx => tr D.val D.property x (sub x hx), q, ?_, ?_, ?_⟩
  · intro s
    obtain_dep ⟨x, hx, sx⟩ := Q.function.2.1 s.val.val ((Q.names s.val).mpr s.property)
    exact ⟨⟨x, hx⟩, sx⟩
  · intro x
    obtain_dep ⟨s, sx⟩ := Q.onto x.val x.property
    have sa := (Q.function.bound_l sx).1
    let t : W.native_l.Domain := ⟨s, Q.inside s sa⟩
    exact ⟨⟨t, (Q.names t).mp sa⟩, sx⟩
  · intro s t x y sx ty
    obtain_dep ⟨a, sa⟩ := name_value_l (R := L) (z := o) (U := U) s.property
    obtain_dep ⟨b, tb⟩ := name_value_l (R := L) (z := o) (U := U) t.property
    have eq := Q.kernel _ _ _ _ _ _ sa tb sx ty
    have mem := Q.member _ _ _ _ _ _ sa tb sx ty
    refine ⟨(show x = y ↔ x.val = y.val from ⟨congrArg Subtype.val, Subtype.ext⟩).trans
      (eq.trans (qval_eq_l O T gen sa tb).symm), ?_⟩
    exact (edges x.val y.val).trans ((and_iff_right x.property).trans ((and_iff_right y.property).trans
      ((rd x.val y.val).trans (mem.trans (qval_mem_forcing_l O T gen sa tb).symm))))

end YesMetaZFC.SetTheory.Multiverse
end _merged_0_SetExtension

section _merged_1_SetForcingClosure
/-! # 可计算饱和家族的集合力迫闭包 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal Model.SmallGraph FirstOrderSemantics
universe u

/-- 稠密集族是地模型中的一个集合。直接在观察者内枚举它，并构造实际名字商。 -/
theorem gh_set_inside_l (V : Mv_bg_m.{u}) (dc : Dc_d V.pair_l V.omega)
    (K : V.world_m) (Z : K.native_l.Models ZF) (count : K.countable_d V.omega)
    (tr : V.model.TransitiveSet K.carrier) (sm : Smem_d V.pair_l K.code K.carrier K.rel)
    {D R z p : K.native_l.Domain} (O : Cond_order_d K.native_l D R z)
    (hp : K.native_l.mem p D) (hn : p ≠ z) :
    ∃ (G : V.model.Domain) (Q : V.world_m), Mv_set_extension_d K Q D R z G := by
  let J := V.pair_l
  let KP₀ := ZF.modelsKP V.zf
  have i : Function.Injective (Subtype.val : K.native_l.Domain → V.model.Domain) :=
    fun _ _ h => Subtype.ext h
  have full := smem_full_l J sm tr
  obtain_dep ⟨w,hw⟩ := ZF.exists_omega Z
  have om := image_omega_l (hEN := V.zf.1) Subtype.val i full Z
    (fun _ => KP.mem_minimal_exists_d KP₀) hw (fun A => KP.difference_exists_d KP₀ A w.val)
  have ew : w.val = V.omega := V.zf.1.eq_of_same_members _ _ (fun x =>
    ⟨om.2 _ V.natural.1 x,V.natural.2 _ om.1 x⟩)
  obtain_dep ⟨A,ha⟩ := dense_family_l Z D R z
  have sa : V.model.MemberSubset A.val K.carrier := fun y hy => tr _ A.property y hy
  obtain_dep ⟨a,ia⟩ := ZF.exists_inclusionInjection V.zf J sa
  obtain_dep ⟨b,ib⟩ := count
  obtain_dep ⟨f,hf⟩ := ZF.exists_compositionInjection V.zf J ia ib
  obtain_dep ⟨G,_,sub,g⟩ := gg_countable_dense_l (ZF.modelsKP Z) V.zf Subtype.val i full O ha om
    (ew.symm ▸ dc) ⟨f,ew.symm ▸ hf⟩ hp hn
  obtain_dep ⟨Q,h⟩ := mv_transitive_extension_l V.zf sm tr Z O
    ((sm.generic_code_l J V.zf.1 tr (ZF.modelsKP Z) D R z G).mpr ⟨sub,g⟩)
  exact ⟨G,Q,h⟩

/-- 在可数传递副本上形成扩张，再沿同构读出原世界的滤子和名字商。 -/
theorem gh_sg_forcing_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (hM : Gh_family_d (gh_sg_m hw) M.code)
    (D R z : M.native_l.Domain) (O : Cond_order_d M.native_l D R z)
    (pos : ∃ p, M.native_l.mem p D ∧ p ≠ z) :
    ∃ (G : SG_set.{u}) (N : (gh_sg_m hw).world_m), Gh_family_d (gh_sg_m hw) N.code ∧
      Mv_set_extension_d M N D R z G ∧ ∀ S, Mv_ssy_d M.native_l S ↔ Mv_ssy_d N.native_l S := by
  let B := gh_sg_m hw
  obtain_dep ⟨cM,sat,count⟩ := gh_family_code_l M hM
  have Z := B.models_l cM
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  let V := B.inside_l M cM ω hω
  obtain_dep ⟨K,KZ,Kc,tr,sm,e,ei,eo,em⟩ := GhTruth.gh_countable_copy_l V Z sat count
  obtain ⟨d,rfl⟩ := eo D
  obtain ⟨r,rfl⟩ := eo R
  obtain ⟨o,rfl⟩ := eo z
  obtain_dep ⟨p,hp,hn⟩ := pos
  obtain ⟨a,rfl⟩ := eo p
  have full b y : M.native_l.mem y (e b) ↔ ∃ x, K.native_l.mem x b ∧ e x = y := by
    obtain ⟨x,rfl⟩ := eo y
    exact (em x b).symm.trans ⟨fun h => ⟨x,h,rfl⟩,fun ⟨t,h,et⟩ => ei et ▸ h⟩
  have entry := image_entry_iff_l e ei full (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l KZ))) Z.1
  have below x y : Below_d K.native_l d r o x y ↔ Below_d M.native_l (e d) (e r) (e o) (e x) (e y) :=
    and_congr (em x d) (and_congr (not_congr ei.eq_iff.symm) (entry x y r))
  have ord : Cond_order_d K.native_l d r o :=
    ⟨fun x h => (entry x x r).mpr (O.refl _ ((em _ _).mp h)),
      fun x y z hx hy hz xy yz => (entry x z r).mpr
        (O.trans _ _ _ ((em _ _).mp hx) ((em _ _).mp hy) ((em _ _).mp hz)
          ((entry _ _ _).mp xy) ((entry _ _ _).mp yz)),
      fun x hx xo => ei (O.zero _ ((em _ _).mp hx) ((entry _ _ _).mp xo))⟩
  obtain_dep ⟨H,Q,hQ⟩ := gh_set_inside_l V (ZFC.dc_l V.pair_l Z hω) K (ZFC.models_zf_l KZ) Kc tr sm
    ord ((em _ _).mpr hp) (fun h => hn (congrArg e h))
  obtain_dep ⟨j,jm,_,jo,_⟩ := mv_set_iso_l (ZFC.models_zf_l KZ) ord hQ
  have QZ := gh_mem_models_l j jo jm (preserves_zfc_l ord KZ hQ.1)
  have Qc := gh_enum_of_inj_l Q.native_l.nonempty
    (Subtype.val : Q.native_l.Domain → V.model.Domain) (fun _ _ h => Subtype.ext h) count
  obtain_dep ⟨N,k,ki,ko,km,_⟩ := gh_sg_encode_l hw Q.native_l Qc
  have NZ := gh_zfc_wf_l SG_set.mem_wf N (gh_mem_models_l k ko km QZ)
  have ns := gh_nonstandard_l (ZF.modelsKP V.zf) hω sat
  have Ns := gh_mem_sat_l k ki ko km (GhTruth.observer_saturated_l V Z ns Q)
  obtain_dep ⟨f,hf⟩ := Qc
  have Nc : ∃ f : Nat → N.native_l.Domain, Function.Surjective f := ⟨k ∘ f,ko.comp hf⟩
  obtain_dep ⟨G,hG⟩ := SG_set.separation M.carrier
    (fun x => ∃ t : K.native_l.Domain, V.model.mem t.val H ∧ (e t).val = x)
  have keeps (x : K.native_l.Domain) : V.model.mem x.val H ↔ B.model.mem (e x).val G := by
    refine ⟨fun h => (hG _).mpr ⟨(e x).property,x,h,rfl⟩,fun h => ?_⟩
    obtain_dep ⟨_,t,ht,eq⟩ := (hG _).mp h
    exact (ei (Subtype.ext eq)) ▸ ht
  have gen : Generic_d M.native_l (e d) (e r) (e o) (fun p => B.model.mem p.val G) := by
    have g := hQ.1
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨t,rfl⟩ := eo x
      obtain_dep ⟨hd,ne⟩ := g.proper t ((keeps t).mpr hx)
      exact ⟨(em _ _).mp hd,fun eq => ne (ei eq)⟩
    · obtain_dep ⟨t,ht⟩ := g.inhabited
      exact ⟨e t,(keeps t).mp ht⟩
    · intro x y hx hy xy
      obtain ⟨p,rfl⟩ := eo x
      obtain ⟨q,rfl⟩ := eo y
      exact (keeps q).mp (g.upward p q ((keeps p).mpr hx) ((em _ _).mpr hy) ((entry _ _ _).mpr xy))
    · intro x y hx hy
      obtain ⟨p,rfl⟩ := eo x
      obtain ⟨q,rfl⟩ := eo y
      obtain_dep ⟨t,ht,tp,tq⟩ := g.directed p q ((keeps p).mpr hx) ((keeps q).mpr hy)
      exact ⟨e t,(keeps t).mp ht,(entry _ _ _).mp tp,(entry _ _ _).mp tq⟩
    · intro x hx A dense
      obtain ⟨p,rfl⟩ := eo x
      obtain ⟨C,rfl⟩ := eo A
      have hd : Dense_d K.native_l d r o (fun t => K.native_l.mem t C) p := by
        intro q hq
        obtain_dep ⟨s,hs,hsC⟩ := dense (e q) ((below q p).mp hq)
        obtain ⟨t,rfl⟩ := eo s
        exact ⟨t,(below t q).mpr hs,(em t C).mpr hsC⟩
      obtain_dep ⟨t,ht,hC⟩ := g.meets p ((keeps p).mpr hx) C hd
      exact ⟨e t,(keeps t).mp ht,(em _ _).mp hC⟩
  -- 沿地同构运输名字和两条原子力迫公式，保持商的核与隶属关系。
  have name (t : K.native_l.Domain) : Name_d K.native_l d t ↔ Name_d M.native_l (e d) (e t) := by
    let ρ : Env K.native_l 2 := ⟨fun i => [d,t].get i,fun _ => t⟩
    let ψ : Formula 1 2 := name_m (.bound 0) (.bound 1)
    exact (name_sat_l _ KZ.1 ρ (.bound 0) (.bound 1)).symm.trans
      ((formula_image_l e eo em ψ ρ).trans (name_sat_l _ Z.1 (image_env_l e ρ) (.bound 0) (.bound 1)))
  have atom (p s t : K.native_l.Domain) :
      (Eq_force_d K.native_l d r o p s t ↔ Eq_force_d M.native_l (e d) (e r) (e o) (e p) (e s) (e t)) ∧
      (Mem_force_d K.native_l d r o p s t ↔ Mem_force_d M.native_l (e d) (e r) (e o) (e p) (e s) (e t)) := by
    let ρ : Env K.native_l 6 := ⟨fun i => [d,r,o,p,s,t].get i,fun _ => p⟩
    let η := image_env_l e ρ
    exact ⟨(eq_force_sat_l _ KZ.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
      ((formula_image_l e eo em (eq_force_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ρ).trans
        (eq_force_sat_l _ Z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))),
      (mem_force_sat_l _ KZ.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
      ((formula_image_l e eo em (mem_force_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ρ).trans
        (mem_force_sat_l _ Z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)))⟩
  have accept {A : K.native_l.Domain → Prop} {C : M.native_l.Domain → Prop}
      (h : ∀ p, A p ↔ C (e p)) :
      (∃ p, V.model.mem p.val H ∧ A p) ↔ (∃ p, B.model.mem p.val G ∧ C p) := by
    refine ⟨fun ⟨p,hp,ha⟩ => ⟨e p,(keeps p).mp hp,(h p).mp ha⟩,?_⟩
    rintro ⟨q,hq,hc⟩
    obtain ⟨p,rfl⟩ := eo q
    exact ⟨p,(keeps p).mpr hq,(h p).mpr hc⟩
  obtain_dep ⟨_,_,q,hq⟩ := hQ
  let A := {t : K.native_l.Domain // Name_d K.native_l d t}
  let C := {t : M.native_l.Domain // Name_d M.native_l (e d) t}
  let v (t : A) : C := ⟨e t.val,(name t.val).mp t.property⟩
  have vo : Function.Surjective v := by
    intro s
    obtain_dep ⟨t,ht⟩ := eo s.val
    have h : Name_d K.native_l d t := (name t).mpr (ht.symm ▸ s.property)
    exact ⟨⟨t,h⟩,Subtype.ext ht⟩
  obtain_dep ⟨F,_,hF⟩ := gh_sg_rel_l hw M.carrier N.carrier (fun t x =>
    ∃ (s : A) (a : Q.native_l.Domain), (v s).val.val = t ∧ (k a).val = x ∧
      V.model.PairMember V.pair_l s.val.val a.val q)
  have push (s : A) (a : Q.native_l.Domain) (h : V.model.PairMember V.pair_l s.val.val a.val q) :
      B.model.PairMember B.pair_l (v s).val.val (k a).val F :=
    (hF _ _).mpr ⟨(v s).val.property,(k a).property,s,a,rfl,rfl,h⟩
  refine ⟨G,N,⟨N,rfl,NZ,Ns,Nc⟩,⟨gen,fun x hx => ((hG x).mp hx).1,F,?_,?_,?_⟩,fun S =>
    (gh_coded_ssy_l V ns Q (ZF.modelsKP (ZFC.models_zf_l QZ)) S).symm.trans (gh_mem_ssy_l k ko km S)⟩
  · intro t
    obtain ⟨s,rfl⟩ := vo t
    obtain_dep ⟨a,ha⟩ := hq.total s
    exact ⟨k a,push s a ha⟩
  · intro x
    obtain ⟨a,rfl⟩ := ko x
    obtain_dep ⟨s,hs⟩ := hq.onto a
    exact ⟨v s,push s a hs⟩
  · intro s t x y sx ty
    obtain_dep ⟨a,i,sa,xi,ai⟩ := ((hF _ _).mp sx).2.2
    obtain_dep ⟨b,j,tb,yj,bj⟩ := ((hF _ _).mp ty).2.2
    have hs : v a = s := Subtype.ext (Subtype.ext sa)
    have ht : v b = t := Subtype.ext (Subtype.ext tb)
    have hx : k i = x := Subtype.ext xi
    have hy : k j = y := Subtype.ext yj
    subst s
    subst t
    subst x
    subst y
    have law := hq.atoms a b i j ai bj
    exact ⟨ki.eq_iff.trans (law.1.trans (accept fun p => (atom p a.val b.val).1)),
      (km i j).symm.trans (law.2.trans (accept fun p => (atom p a.val b.val).2))⟩

end YesMetaZFC.SetTheory.Multiverse
end _merged_1_SetForcingClosure
