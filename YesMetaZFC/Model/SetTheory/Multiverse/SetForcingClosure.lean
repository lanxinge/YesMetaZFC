import YesMetaZFC.Model.SetTheory.Multiverse.DefinedClasses
import YesMetaZFC.Model.SetTheory.Multiverse.SetExtension
import YesMetaZFC.Model.Forcing.Ground.CountableDense
import YesMetaZFC.Model.Forcing.Ground.Collapse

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
  obtain ⟨w,hw⟩ := ZF.exists_omega Z
  have om := image_omega_l (hEN := V.zf.1) Subtype.val i full Z
    (fun _ => KP.mem_minimal_exists_d KP₀) hw (fun A => KP.difference_exists_d KP₀ A w.val)
  have ew : w.val = V.omega := V.zf.1.eq_of_same_members _ _ (fun x =>
    ⟨om.2 _ V.natural.1 x,V.natural.2 _ om.1 x⟩)
  obtain ⟨A,ha⟩ := dense_family_l Z D R z
  have sa : V.model.MemberSubset A.val K.carrier := fun y hy => tr _ A.property y hy
  obtain ⟨a,ia⟩ := ZF.exists_inclusionInjection V.zf J sa
  obtain ⟨b,ib⟩ := count
  obtain ⟨f,hf⟩ := ZF.exists_compositionInjection V.zf J ia ib
  obtain ⟨G,_,sub,g⟩ := gg_countable_dense_l (ZF.modelsKP Z) V.zf Subtype.val i full O ha om
    (ew.symm ▸ dc) ⟨f,ew.symm ▸ hf⟩ hp hn
  obtain ⟨Q,h⟩ := mv_transitive_extension_l V.zf sm tr Z O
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
  obtain ⟨cM,sat,count⟩ := gh_family_code_l M hM
  have Z := B.models_l cM
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  let V := B.inside_l M cM ω hω
  obtain ⟨K,KZ,Kc,tr,sm,e,ei,eo,em⟩ := GhTruth.gh_countable_copy_l V Z sat count
  obtain ⟨d,rfl⟩ := eo D
  obtain ⟨r,rfl⟩ := eo R
  obtain ⟨o,rfl⟩ := eo z
  obtain ⟨p,hp,hn⟩ := pos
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
  obtain ⟨H,Q,hQ⟩ := gh_set_inside_l V (ZFC.dc_l V.pair_l Z hω) K (ZFC.models_zf_l KZ) Kc tr sm
    ord ((em _ _).mpr hp) (fun h => hn (congrArg e h))
  obtain ⟨j,jm,_,jo,_⟩ := mv_set_iso_l (ZFC.models_zf_l KZ) ord hQ
  have QZ := gh_mem_models_l j jo jm (preserves_zfc_l ord KZ hQ.1)
  have Qc := gh_enum_of_inj_l Q.native_l.nonempty
    (Subtype.val : Q.native_l.Domain → V.model.Domain) (fun _ _ h => Subtype.ext h) count
  obtain ⟨N,k,ki,ko,km,_⟩ := gh_sg_encode_l hw Q.native_l Qc
  have NZ := gh_zfc_wf_l SG_set.mem_wf N (gh_mem_models_l k ko km QZ)
  have ns := gh_nonstandard_l (ZF.modelsKP V.zf) hω sat
  have Ns := gh_mem_sat_l k ki ko km (GhTruth.observer_saturated_l V Z ns Q)
  obtain ⟨f,hf⟩ := Qc
  have Nc : ∃ f : Nat → N.native_l.Domain, Function.Surjective f := ⟨k ∘ f,ko.comp hf⟩
  obtain ⟨G,hG⟩ := SG_set.separation M.carrier
    (fun x => ∃ t : K.native_l.Domain, V.model.mem t.val H ∧ (e t).val = x)
  have keeps (x : K.native_l.Domain) : V.model.mem x.val H ↔ B.model.mem (e x).val G := by
    refine ⟨fun h => (hG _).mpr ⟨(e x).property,x,h,rfl⟩,fun h => ?_⟩
    obtain ⟨_,t,ht,eq⟩ := (hG _).mp h
    exact (ei (Subtype.ext eq)) ▸ ht
  have gen : Generic_d M.native_l (e d) (e r) (e o) (fun p => B.model.mem p.val G) := by
    have g := hQ.1
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨t,rfl⟩ := eo x
      obtain ⟨hd,ne⟩ := g.proper t ((keeps t).mpr hx)
      exact ⟨(em _ _).mp hd,fun eq => ne (ei eq)⟩
    · obtain ⟨t,ht⟩ := g.inhabited
      exact ⟨e t,(keeps t).mp ht⟩
    · intro x y hx hy xy
      obtain ⟨p,rfl⟩ := eo x
      obtain ⟨q,rfl⟩ := eo y
      exact (keeps q).mp (g.upward p q ((keeps p).mpr hx) ((em _ _).mpr hy) ((entry _ _ _).mpr xy))
    · intro x y hx hy
      obtain ⟨p,rfl⟩ := eo x
      obtain ⟨q,rfl⟩ := eo y
      obtain ⟨t,ht,tp,tq⟩ := g.directed p q ((keeps p).mpr hx) ((keeps q).mpr hy)
      exact ⟨e t,(keeps t).mp ht,(entry _ _ _).mp tp,(entry _ _ _).mp tq⟩
    · intro x hx A dense
      obtain ⟨p,rfl⟩ := eo x
      obtain ⟨C,rfl⟩ := eo A
      have hd : Dense_d K.native_l d r o (fun t => K.native_l.mem t C) p := by
        intro q hq
        obtain ⟨s,hs,hsC⟩ := dense (e q) ((below q p).mp hq)
        obtain ⟨t,rfl⟩ := eo s
        exact ⟨t,(below t q).mpr hs,(em t C).mpr hsC⟩
      obtain ⟨t,ht,hC⟩ := g.meets p ((keeps p).mpr hx) C hd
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
  obtain ⟨_,_,q,hq⟩ := hQ
  let A := {t : K.native_l.Domain // Name_d K.native_l d t}
  let C := {t : M.native_l.Domain // Name_d M.native_l (e d) t}
  let v (t : A) : C := ⟨e t.val,(name t.val).mp t.property⟩
  have vo : Function.Surjective v := by
    intro s
    obtain ⟨t,ht⟩ := eo s.val
    have h : Name_d K.native_l d t := (name t).mpr (ht.symm ▸ s.property)
    exact ⟨⟨t,h⟩,Subtype.ext ht⟩
  obtain ⟨F,_,hF⟩ := gh_sg_rel_l hw M.carrier N.carrier (fun t x =>
    ∃ (s : A) (a : Q.native_l.Domain), (v s).val.val = t ∧ (k a).val = x ∧
      V.model.PairMember V.pair_l s.val.val a.val q)
  have push (s : A) (a : Q.native_l.Domain) (h : V.model.PairMember V.pair_l s.val.val a.val q) :
      B.model.PairMember B.pair_l (v s).val.val (k a).val F :=
    (hF _ _).mpr ⟨(v s).val.property,(k a).property,s,a,rfl,rfl,h⟩
  refine ⟨G,N,⟨N,rfl,NZ,Ns,Nc⟩,⟨gen,fun x hx => ((hG x).mp hx).1,F,?_,?_,?_⟩,fun S =>
    (gh_coded_ssy_l V ns Q (ZF.modelsKP (ZFC.models_zf_l QZ)) S).symm.trans (gh_mem_ssy_l k ko km S)⟩
  · intro t
    obtain ⟨s,rfl⟩ := vo t
    obtain ⟨a,ha⟩ := hq.total s
    exact ⟨k a,push s a ha⟩
  · intro x
    obtain ⟨a,rfl⟩ := ko x
    obtain ⟨s,hs⟩ := hq.onto a
    exact ⟨v s,push s a hs⟩
  · intro s t x y sx ty
    obtain ⟨a,i,sa,xi,ai⟩ := ((hF _ _).mp sx).2.2
    obtain ⟨b,j,tb,yj,bj⟩ := ((hF _ _).mp ty).2.2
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
