import YesMetaZFC.Model.SetTheory.Multiverse.ClassGeneric
import YesMetaZFC.Model.SetTheory.Multiverse.ClassNames
import YesMetaZFC.Model.SetTheory.Multiverse.CodedStandardSystem

/-! # 可计算饱和家族的类力迫闭包 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal Model.SmallGraph
universe u

theorem gh_sg_class_forcing_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (hM : Gh_family_d (gh_sg_m hw) M.code)
    (P : Mv_poset_m M w) (pres : P.preserves_d) :
    ∃ (G : SG_set.{u}) (N : (gh_sg_m hw).world_m), Gh_family_d (gh_sg_m hw) N.code ∧
      P.generic_d G ∧ P.extension_d G N ∧ ∀ S, Mv_ssy_d M.native_l S ↔ Mv_ssy_d N.native_l S := by
  let B := gh_sg_m hw
  let I := B.pair_l
  obtain_dep ⟨cM,sat,count⟩ := gh_family_code_l M hM
  have MZ := B.models_l cM
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l MZ)
  let V := B.inside_l M cM ω hω
  let J := V.pair_l
  obtain_dep ⟨K,KZ,Kc,tr,sm,e,ei,eo,em⟩ := GhTruth.gh_countable_copy_l V MZ sat count
  let Z := ZFC.models_zf_l KZ
  let WK := ZF.modelsKP Z
  obtain_dep ⟨Q,H,G,qread,qK,hQ,gen,hit⟩ :=
    gh_cg_generic_l hw MZ.1 P V (ZFC.dc_l J MZ hω) K Kc e ei eo em
  have Hne : ∃ t, V.model.mem t H := by
    obtain_dep ⟨x,hx⟩ := gen.2.1
    obtain_dep ⟨a,_,_,_,ha⟩ := P.conditions
    have xm := ((ha x).mp (gen.1 x hx)).1
    obtain_dep ⟨t,ht⟩ := eo ⟨x,xm⟩
    exact ⟨t.val,(hit t).mpr ((congrArg (fun a : M.native_l.Domain => a.val) ht).symm ▸ hx)⟩
  obtain_dep ⟨a,φ,cl,ref⟩ := gh_sg_def_source_l hw MZ.1 P.conditions K e eo em
  let ψ : UnarySchema 1 := {code := closedₛ[cl] φ}
  let ρ : Env K.native_l 1 := ⟨fun _ => a,fun _ => a⟩
  have cond (t : K.native_l.Domain) : ψ.denote ρ t ↔ V.model.mem t.val Q :=
    (UnarySchema.read_open φ cl ρ t).trans ((ref t).trans (qread t).symm)
  obtain_dep ⟨L,F,ev⟩ := cv_model_l V K Z tr sm qK hQ Hne ψ ρ cond
  have Lc := gh_enum_of_inj_l L.native_l.nonempty
    (Subtype.val : L.native_l.Domain → V.model.Domain) (fun _ _ h => Subtype.ext h) count
  obtain_dep ⟨N,k,ki,ko,km,_⟩ := gh_sg_encode_l hw L.native_l Lc
  have Le := smem_ext_l J ev.smem.1 ev.smem.2 ev.transitive V.zf.1
  have Ne : Extensional N.native_l := ⟨fun x y h => by
    obtain ⟨a,rfl⟩ := ko x
    obtain ⟨b,rfl⟩ := ko y
    exact congrArg k (Le.eq_of_same_members a b
      (fun s => (km s a).trans ((h (k s)).trans (km s b).symm)))⟩
  let l (x : K.native_l.Domain) : L.native_l.Domain := ⟨x.val,ev.ground x⟩
  obtain_dep ⟨r,er⟩ := Classical.axiomOfChoice eo
  have re (x : K.native_l.Domain) : r (e x) = x := ei (er (e x))
  have ri : Function.Injective r := fun a b eq => (er a).symm.trans ((congrArg e eq).trans (er b))
  let j := k ∘ l ∘ r
  have ji : Function.Injective j := ki.comp ((show Function.Injective l from
    fun _ _ h => Subtype.ext (congrArg (fun x : L.native_l.Domain => x.val) h)).comp ri)
  -- 在小图背景中收集地嵌入和名字值图，然后逐项读取类扩张证书。
  obtain_dep ⟨Jg,Jinj,je⟩ := gh_sg_inj_l hw (X := M.carrier) (Y := N.carrier) j ji
  have jkey (t : K.native_l.Domain) (x : L.native_l.Domain) :
      B.model.PairMember I (e t).val (k x).val Jg ↔ x.val = t.val := by
    have jg : (k x).val = (j (e t)).val ↔ x.val = t.val := by
      change (k x).val = (k (l (r (e t)))).val ↔ _
      rw [re]
      exact ⟨fun h => congrArg (fun x : L.native_l.Domain => x.val) (ki (Subtype.ext h)),
        fun h => congrArg (fun x : L.native_l.Domain => (k x).val) (Subtype.ext h)⟩
    exact (je _ _).trans ⟨fun ⟨a,ha,eq⟩ => jg.mp (by rw [← show a = e t from Subtype.ext ha]; exact eq.symm),
      fun h => ⟨e t,rfl,(jg.mpr h).symm⟩⟩
  obtain_dep ⟨Fg,_,fe⟩ := gh_sg_rel_l hw M.carrier N.carrier (fun t x =>
    ∃ (s : K.native_l.Domain) (a : L.native_l.Domain), (e s).val = t ∧ (k a).val = x ∧
      V.model.PairMember J s.val a.val F)
  have fkey (t : K.native_l.Domain) (x : L.native_l.Domain) :
      B.model.PairMember I (e t).val (k x).val Fg ↔ V.model.PairMember J t.val x.val F := by
    refine ⟨fun h => ?_,fun h => (fe _ _).mpr ⟨(e t).property,(k x).property,t,x,rfl,rfl,h⟩⟩
    obtain_dep ⟨s,a,hs,ha,sa⟩ := ((fe _ _).mp h).2.2
    exact ei (Subtype.ext hs) ▸ ki (Subtype.ext ha) ▸ sa
  have full (x : K.native_l.Domain) (y : M.native_l.Domain) :
      M.native_l.mem y (e x) ↔ ∃ t, K.native_l.mem t x ∧ e t = y := by
    obtain ⟨t,rfl⟩ := eo y
    exact (em t x).symm.trans ⟨fun h => ⟨t,h,rfl⟩,fun ⟨s,h,es⟩ => ei es ▸ h⟩
  have entry := image_entry_iff_l e ei full (KP.exists_pair WK) MZ.1
  let incl : K.native_l.Domain → V.model.Domain := Subtype.val
  have incli : Function.Injective incl := fun _ _ h => Subtype.ext h
  have vk := smem_full_l J sm tr
  have supp (S : K.native_l.Domain) : P.support_d (e S) ↔ Supp_d V.model Q S.val :=
    (cv_supp_image_l WK MZ.1 e ei full (Q := fun b => B.model.mem b.val P.carrier) qread S).symm.trans
      (cv_supp_image_l WK V.zf.1 incl incli vk (Q := fun b => V.model.mem b Q) (fun _ => Iff.rfl) S)
  have name (t : K.native_l.Domain) : P.name_d (e t) ↔ Cv_name_d K Q t := by
    refine ⟨?_,?_⟩
    · rintro ⟨S,ht,hs⟩
      obtain ⟨T,rfl⟩ := eo S
      exact ⟨T,(image_member_l incl incli vk).mpr ((em _ _).mpr ht),(supp T).mp hs⟩
    · rintro ⟨S,ht,hs⟩
      exact ⟨e S,(em _ _).mp ((image_member_l incl incli vk).mp ht),(supp S).mpr hs⟩
  have check (p a t : K.native_l.Domain) :
      Check_d K.native_l p a t ↔ Check_d M.native_l (e p) (e a) (e t) := by
    let ρ : Env K.native_l 3 := ⟨fun i => [p,a,t].get i,fun _ => t⟩
    let ψ : Formula 1 3 := check_m (.bound 0) (.bound 1) (.bound 2)
    exact (check_sat_l K.native_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((formula_image_l e eo em ψ ρ).trans (check_sat_l M.native_l MZ.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))
  let lval : L.native_l.Domain → V.model.Domain := Subtype.val
  have li : Function.Injective lval := fun _ _ h => Subtype.ext h
  have vl := smem_full_l J ev.smem ev.transitive
  have lmem {x y : L.native_l.Domain} : V.model.mem x.val y.val ↔ L.native_l.mem x y :=
    image_member_l lval li vl
  have lr (x y z : L.native_l.Domain) :
      Entry_d N.native_l (k x) (k y) (k z) ↔ Entry_d V.model x.val y.val z.val := by
    let ρ : Env L.native_l 3 := ⟨fun i => [x,y,z].get i,fun _ => z⟩
    let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
    exact (rd_entry0_sat_l Ne (image_env_l k ρ) (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((formula_image_l k ko km φ ρ).symm.trans
        ((delta0_image_l lval li vl (show φ.IsDelta0 from rd_entry0_delta_l ..) ρ).trans
          (rd_entry0_sat_l V.zf.1 (image_env_l lval ρ) (.bound 0) (.bound 1) (.bound 2))))
  have lk (z x y : L.native_l.Domain) (h : KPair_d V.model z.val x.val y.val) :
      KPair_d N.native_l (k z) (k x) (k y) := by
    let ρ : Env L.native_l 3 := ⟨fun i => [z,x,y].get i,fun _ => z⟩
    let φ : Formula 1 3 := kpair0_m (.bound 0) (.bound 1) (.bound 2)
    exact (kpair0_sat_l Ne (image_env_l k ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((formula_image_l k ko km φ ρ).mp
        ((delta0_image_l lval li vl (show φ.IsDelta0 from kpair0_delta_l ..) ρ).mpr
          ((kpair0_sat_l V.zf.1 (image_env_l lval ρ) (.bound 0) (.bound 1) (.bound 2)).mpr h)))
  have val : P.extension_d G N := by
    refine_pack ⟨Jg,Fg,Ne,Jinj,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b y ab
      obtain ⟨t,rfl⟩ := eo a
      obtain ⟨c,rfl⟩ := ko b
      obtain ⟨s,rfl⟩ := ko y
      have ct := (jkey t c).mp ab
      refine ((km s c).symm.trans lmem.symm).trans ⟨?_,?_⟩
      · intro h
        obtain_dep ⟨x,xt,eq⟩ := (vk t s.val).mp (ct ▸ h)
        exact ⟨e x,(em x t).mp xt,(jkey x s).mpr eq.symm⟩
      · rintro ⟨x,xt,xs⟩
        obtain ⟨r,rfl⟩ := eo x
        exact ct.symm ▸ ((jkey r s).mp xs).symm ▸ (image_member_l incl incli vk).mpr ((em r t).mpr xt)
    · intro t nt
      obtain ⟨s,rfl⟩ := eo t
      obtain_dep ⟨x,sx⟩ := ev.total s ((name s).mp nt)
      exact ⟨k x,(fkey s x).mpr sx⟩
    · intro t x y tx ty
      obtain ⟨s,rfl⟩ := eo t
      obtain ⟨a,rfl⟩ := ko x
      obtain ⟨b,rfl⟩ := ko y
      exact congrArg k (Subtype.ext (ev.unique s _ _ ((fkey s a).mp tx) ((fkey s b).mp ty)))
    · intro x
      obtain ⟨a,rfl⟩ := ko x
      obtain_dep ⟨s,ns,sa⟩ := ev.onto a
      exact ⟨e s,(name s).mpr ns,(fkey s a).mpr sa⟩
    · intro p a t y pg ca ay
      obtain ⟨b,rfl⟩ := eo p
      obtain ⟨c,rfl⟩ := eo a
      obtain ⟨s,rfl⟩ := eo t
      obtain ⟨v,rfl⟩ := ko y
      exact (fkey s v).mpr (((jkey c v).mp ay).symm ▸
        ev.check b c s ((hit b).mpr pg) ((check b c s).mpr ca))
    · intro t x y _ tx
      obtain ⟨s,rfl⟩ := eo t
      obtain ⟨a,rfl⟩ := ko x
      obtain ⟨b,rfl⟩ := ko y
      refine ((km b a).symm.trans lmem.symm).trans ((ev.value s a.val ((fkey s a).mp tx) b.val).trans ⟨?_,?_⟩)
      · rintro ⟨r,p,rp,pH,rv⟩
        exact ⟨e r,e p,(entry _ _ _).mp rp,(hit p).mp pH,(fkey r b).mpr rv⟩
      · rintro ⟨r,p,rp,pG,rv⟩
        obtain ⟨t,rfl⟩ := eo r
        obtain ⟨q,rfl⟩ := eo p
        exact ⟨t,q,(entry _ _ _).mpr rp,(hit q).mpr pG,(fkey t b).mp rv⟩
    · intro S hS
      obtain ⟨T,rfl⟩ := eo S
      obtain_dep ⟨f,loc,pairs⟩ := ev.local_graph T ((supp T).mp hS)
      refine ⟨k f,fun a x => ?_,?_⟩
      · obtain ⟨a,rfl⟩ := ko a
        obtain ⟨x,rfl⟩ := ko x
        exact (lr a x f).trans ((loc a.val x.val).trans
          ⟨fun ⟨t,ht,eq,tx⟩ => ⟨e t,(em t T).mp ht,(jkey t a).mpr eq.symm,(fkey t x).mpr tx⟩,
            fun ⟨t,ht,ta,tx⟩ => by
              obtain ⟨s,rfl⟩ := eo t
              exact ⟨s,(em s T).mpr ht,((jkey s a).mp ta).symm,(fkey s x).mp tx⟩⟩)
      · intro z hz
        obtain ⟨p,rfl⟩ := ko z
        obtain_dep ⟨x,y,pair⟩ := pairs p.val (lmem.mpr ((km p f).mpr hz))
        have code := pair
        obtain_dep ⟨a,b,_,hb,hp⟩ := pair
        have bL := ev.transitive p.val p.property b ((hp b).mpr (.inr rfl))
        let x₀ : L.native_l.Domain := ⟨x,ev.transitive b bL x ((hb x).mpr (.inl rfl))⟩
        let y₀ : L.native_l.Domain := ⟨y,ev.transitive b bL y ((hb y).mpr (.inr rfl))⟩
        exact ⟨k x₀,k y₀,lk p x₀ y₀ code⟩
  -- 保持假设作用于刚构造的扩张。饱和性来自它在观察者中的集合呈现。
  have NZ := (pres G gen).2 N val
  have ns := gh_nonstandard_l (ZF.modelsKP V.zf) hω sat
  have Ns := gh_mem_sat_l k ki ko km (GhTruth.observer_saturated_l V MZ ns L)
  obtain_dep ⟨c,hc⟩ := Lc
  have LZ := gh_mem_models_inv_l k ki ko km (B.models_l NZ)
  exact_pack ⟨G,N,⟨N,rfl,NZ,Ns,k ∘ c,ko.comp hc⟩,gen,val,fun S =>
    (gh_coded_ssy_l V ns L (ZF.modelsKP (ZFC.models_zf_l LZ)) S).symm.trans (gh_mem_ssy_l k ko km S)⟩

end YesMetaZFC.SetTheory.Multiverse
