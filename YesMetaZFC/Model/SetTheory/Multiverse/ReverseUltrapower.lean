import YesMetaZFC.Model.SetTheory.Multiverse.ReverseEmbedding
import YesMetaZFC.Model.SetTheory.Multiverse.UltrapowerCopy
import YesMetaZFC.Model.SetTheory.Multiverse.UltrafilterExtension

/-! # 强反向超幂

原模型的内部超幂在观察者中有集合呈现。常值嵌入保持标准系统，且超幂中
每个集合在地面上有自然数迹。固定给定超滤子的像后，超幂再次同构于原模型。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal Model.SmallGraph FirstOrderSemantics
universe u

/-- 超幂常值像的标准数迹与地面相同。带一个指定参数回拉同构。 -/
theorem gh_nu_point_l (V : Mv_bg_m.{u}) (VZ : V.model.Models ZFC) (ns : ¬ Omega_std_d V.omega)
    (count : ∃ e : Nat → V.model.Domain, Function.Surjective e)
    (K Q : V.world_m) (KZ : K.native_l.Models ZFC) {d u : K.native_l.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := K.native_l) d u) {p : V.model.Domain}
    (hp : let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l KZ))
      Mv_quotient_d Q p (fun s : Nu_rep_m I d => s.graph.val) (Nu_eq_d I u) (Nu_mem_d I u))
    (a₀ : K.native_l.Domain) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l KZ))
    ∃ (f : K.native_l.Domain → Q.native_l.Domain) (g : Q.native_l.Domain → K.native_l.Domain),
      Q.native_l.Models ZFC ∧ Pe_d f ∧
      (∀ x, ∃ s : Nu_rep_m I d, Nu_const_d I x s ∧
        V.model.PairMember V.pair_l s.graph.val (f x).val p) ∧
      Function.Injective g ∧ Function.Surjective g ∧
      (∀ x y, Q.native_l.mem x y ↔ K.native_l.mem (g x) (g y)) ∧ g (f a₀) = a₀ := by
  let Z := ZFC.models_zf_l KZ
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨i,_,io,im,iq⟩ := gh_nu_iso_l Q Z ultra.1 hp
  let L := nu_structure_l I ultra.1 Z
  have QZ := gh_mem_models_l i io im (nu_models_zfc_l KZ ultra)
  obtain_dep ⟨j,hj⟩ := Classical.axiomOfChoice (nu_image_total_l I ultra.1 Z)
  let f (x : K.native_l.Domain) := i (j x)
  have pe : Pe_d f := by
    intro n φ cl ρ
    let η : Env L n := image_env_l (N := L) j ρ
    exact (nu_project_elementary_l KZ ultra φ cl ρ η (fun k => hj (ρ.bound k))).symm.trans
      (formula_image_l i io im φ η)
  have mem (x y : K.native_l.Domain) : Q.native_l.mem (f x) (f y) ↔ K.native_l.mem x y :=
    (im (j x) (j y)).symm.trans (nu_image_member_l I ultra.1 ultra.2.1 (hj x) (hj y))
  obtain_dep ⟨a,ha⟩ := ZF.exists_omega Z
  obtain_dep ⟨b,hb⟩ := ZF.exists_omega (ZFC.models_zf_l QZ)
  have ssy (P : Nat → Prop) : Mv_ssy_d K.native_l P ↔ Mv_ssy_d Q.native_l P := by
    refine ⟨fun ⟨x,hx⟩ => ⟨f x,fun n => ?_⟩,?_⟩
    · obtain_dep ⟨k,hk⟩ := num_exists_l (ZF.modelsKP Z) n
      exact (gh_trace_at_l QZ.1 ((gh_pe_num_l pe n).mp hk)).trans
        ((mem k x).trans ((gh_trace_at_l KZ.1 hk).symm.trans (hx n)))
    · rintro ⟨x,hx⟩
      obtain ⟨t,rfl⟩ := io x
      obtain_dep ⟨s,_,hs⟩ := nu_trace_l KZ ultra a t
      refine ⟨s,fun n => ?_⟩
      obtain_dep ⟨k,hk⟩ := num_exists_l (ZF.modelsKP Z) n
      exact (gh_trace_at_l KZ.1 hk).trans
        ((hs k (j k) (num_mem_l Z.1 ha hk) (hj k)).symm.trans
          ((im (j k) t).trans ((gh_trace_at_l QZ.1 ((gh_pe_num_l pe n).mp hk)).symm.trans (hx n))))
  obtain_dep ⟨k,hk⟩ := gh_enum_of_inj_l K.native_l.nonempty
    (Subtype.val : K.native_l.Domain → V.model.Domain) (fun _ _ eq => Subtype.ext eq) count
  obtain_dep ⟨m,hm⟩ := gh_enum_of_inj_l Q.native_l.nonempty
    (Subtype.val : Q.native_l.Domain → V.model.Domain) (fun _ _ eq => Subtype.ext eq) count
  have agree := GhTruth.gh_pe_point_l KZ.1 QZ.1 pe a₀
  obtain_dep ⟨g,⟨gi,go⟩,gm,gu⟩ := gh_pointed_iso_l (ZF.modelsKP (ZFC.models_zf_l QZ))
    (ZF.modelsKP Z) hb ha (GhTruth.observer_saturated_l V VZ ns Q) (GhTruth.observer_saturated_l V VZ ns K)
    (fun P => (ssy P).symm) m k hm hk [(f a₀,a₀)] agree.symm_l
  refine_pack ⟨f,g,QZ,pe,fun x => ?_,gi,go,gm,gu _ List.mem_cons_self⟩
  obtain_dep ⟨s,hs,js⟩ := hj x
  have pair := iq s
  rw [js] at pair
  exact ⟨s,hs,pair⟩

theorem gh_sg_strong_reverse_ultrapower_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (hM : Gh_family_d (gh_sg_m hw) M.code)
    (D U : M.native_l.Domain) (hU : FilterZF.Maximal_d (ℳ := M.native_l) D U) :
    ∃ (q : SG_set.{u}) (z : M.zfc_d w), (gh_sg_m hw).ultrapower_d M M z D U q ∧
      (gh_sg_m hw).constant_image_d z D U q U := by
  let B := gh_sg_m hw
  obtain_dep ⟨cM,Ms,Mc⟩ := gh_family_code_l M hM
  have MZ := B.models_l cM
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l MZ)
  let V := B.inside_l M cM ω hω
  have ns := gh_nonstandard_l (ZF.modelsKP V.zf) hω Ms
  obtain_dep ⟨K,KZ,_,tr,sm,e,ei,eo,em⟩ := GhTruth.gh_countable_copy_l V MZ Ms Mc
  obtain ⟨d,rfl⟩ := eo D
  obtain ⟨u,rfl⟩ := eo U
  let Z := ZFC.models_zf_l KZ
  let I := kp_pair_l (ZF.modelsKP Z)
  let J := B.local_pair_l cM
  have ultra : FilterZF.Maximal_d (ℳ := K.native_l) d u := by
    let ρ : Env K.native_l 2 := ⟨fun i => [d,u].get i,fun _ => u⟩
    exact (FilterZF.maximal_sat_d ρ (.bound 0) (.bound 1)).mp
      ((formula_image_l e eo em (FilterZF.maximal_m (.bound 0) (.bound 1)) ρ).mpr
        ((FilterZF.maximal_sat_d (image_env_l e ρ) (.bound 0) (.bound 1)).mpr hU))
  obtain_dep ⟨Q,p,hp,_⟩ := gh_nu_copy_l V K Z tr sm d u ultra.1
  obtain_dep ⟨f,g,_,_,fc,gi,go,gm,gu⟩ := gh_nu_point_l V MZ ns Mc K Q KZ ultra hp u
  have full x y : M.native_l.mem y (e x) ↔ ∃ t, K.native_l.mem t x ∧ e t = y := by
    obtain ⟨r,rfl⟩ := eo y
    exact (em r x).symm.trans ⟨fun h => ⟨r,h,rfl⟩,fun ⟨t,h,eq⟩ => ei eq ▸ h⟩
  have pair (x y h : K.native_l.Domain) :
      K.native_l.PairMember I x y h ↔ M.native_l.PairMember J (e x) (e y) (e h) :=
    image_entry_iff_l e ei full (KP.exists_pair (ZF.modelsKP Z)) MZ.1 x y h
  have reps (t : K.native_l.Domain) : (∃ C, Fn0_d d C t) ↔ ∃ C, Fn0_d (e d) C (e t) := by
    let ρ : Env K.native_l 2 := ⟨fun i => [d,t].get i,fun _ => t⟩
    let ψ : Formula 1 2 := .existsE (fn0_m (.bound 1) .newest (.bound 2))
    have read : Formula.satisfies ρ ψ ↔ ∃ C, Fn0_d d C t :=
      (Formula.satisfies_exists_iff ρ _).trans
        (exists_congr fun x => fn0_sat_l Z.1 (ρ.push x) (.bound 1) .newest (.bound 2))
    have read' : Formula.satisfies (image_env_l e ρ) ψ ↔ ∃ C, Fn0_d (e d) C (e t) :=
      (Formula.satisfies_exists_iff (image_env_l e ρ) _).trans
        (exists_congr fun x => fn0_sat_l MZ.1 ((image_env_l e ρ).push x) (.bound 1) .newest (.bound 2))
    exact read.symm.trans ((formula_image_l e eo em ψ ρ).trans read')
  have graphs (t : K.native_l.Domain) :
      K.native_l.IsSetFunction I t ∧ K.native_l.IsDomainOf I d t ↔
        M.native_l.IsSetFunction J (e t) ∧ M.native_l.IsDomainOf J (e d) (e t) :=
    (gh_rep_bound_l Z d t).symm.trans ((reps t).trans (gh_rep_bound_l (ZFC.models_zf_l MZ) (e d) (e t)))
  let A := Nu_rep_m I d
  let C := Nu_rep_m J (e d)
  have same {s t : C} (h : s.graph = t.graph) : s = t := by
    cases s
    cases t
    cases h
    rfl
  let v (t : A) : C := ⟨e t.graph,((graphs _).mp ⟨t.function,t.domain⟩).1,
    ((graphs _).mp ⟨t.function,t.domain⟩).2⟩
  have vo : Function.Surjective v := by
    intro t
    obtain_dep ⟨r,hr⟩ := eo t.graph
    have h₁ : M.native_l.IsSetFunction J (e r) := hr.symm ▸ t.function
    have h₂ : M.native_l.IsDomainOf J (e d) (e r) := hr.symm ▸ t.domain
    obtain ⟨r₁,r₂⟩ := (graphs r).mpr ⟨h₁,h₂⟩
    let s : A := ⟨r,r₁,r₂⟩
    exact ⟨s,same hr⟩
  have atom {E : K.native_l.Domain → K.native_l.Domain → Prop}
      {F : M.native_l.Domain → M.native_l.Domain → Prop}
      (h : ∀ x y, E x y ↔ F (e x) (e y)) (s t : A) :
      Nu_atom_d I u E s t ↔ Nu_atom_d J (e u) F (v s) (v t) := by
    constructor
    · rintro ⟨c,hc,read⟩
      refine ⟨e c,(em _ _).mp hc,fun n hn => ?_⟩
      obtain ⟨k,rfl⟩ := eo n
      obtain_dep ⟨x,y,kx,ky,xy⟩ := read k ((em _ _).mpr hn)
      exact ⟨e x,e y,(pair _ _ _).mp kx,(pair _ _ _).mp ky,(h _ _).mp xy⟩
    · rintro ⟨c,hc,read⟩
      obtain ⟨a,rfl⟩ := eo c
      refine ⟨a,(em _ _).mpr hc,fun k hk => ?_⟩
      obtain_dep ⟨x,y,kx,ky,xy⟩ := read (e k) ((em _ _).mp hk)
      obtain ⟨s,rfl⟩ := eo x
      obtain ⟨t,rfl⟩ := eo y
      exact ⟨s,t,(pair _ _ _).mpr kx,(pair _ _ _).mpr ky,(h _ _).mpr xy⟩
  let r := e ∘ g
  have ri : Function.Injective r := ei.comp gi
  have ro : Function.Surjective r := eo.comp go
  obtain_dep ⟨q,_,hq⟩ := gh_sg_rel_l hw M.carrier M.carrier (fun t x =>
    ∃ (s : A) (a : Q.native_l.Domain), (v s).graph.val = t ∧ (r a).val = x ∧
      V.model.PairMember V.pair_l s.graph.val a.val p)
  have push (s : A) (a : Q.native_l.Domain) (h : V.model.PairMember V.pair_l s.graph.val a.val p) :
      B.model.PairMember B.pair_l (v s).graph.val (r a).val q :=
    (hq _ _).mpr ⟨(v s).graph.property,(r a).property,s,a,rfl,rfl,h⟩
  have read (s : C) (x : M.native_l.Domain) (sx : B.model.PairMember B.pair_l s.graph.val x.val q) :
      ∃ a : A, ∃ b : Q.native_l.Domain, v a = s ∧ r b = x ∧
        V.model.PairMember V.pair_l a.graph.val b.val p := by
    obtain_dep ⟨a,b,sa,bx,ab⟩ := ((hq _ _).mp sx).2.2
    exact ⟨a,b,same (Subtype.ext sa),Subtype.ext bx,ab⟩
  have ext : Mv_quotient_d M q (fun t : C => t.graph.val) (Nu_eq_d J (e u)) (Nu_mem_d J (e u)) := by
    refine ⟨?_,?_,?_⟩
    · intro s
      obtain ⟨t,rfl⟩ := vo s
      obtain_dep ⟨x,hx⟩ := hp.total t
      exact ⟨r x,push t x hx⟩
    · intro x
      obtain ⟨a,rfl⟩ := ro x
      obtain_dep ⟨s,hs⟩ := hp.onto a
      exact ⟨v s,push s a hs⟩
    · intro s t x y sx ty
      obtain_dep ⟨a,i,rfl,rfl,ai⟩ := read s x sx
      obtain_dep ⟨b,j,rfl,rfl,bj⟩ := read t y ty
      have law := hp.atoms a b i j ai bj
      exact ⟨ri.eq_iff.trans (law.1.trans (atom (fun _ _ => ei.eq_iff.symm) a b)),
        ((em _ _).symm.trans (gm _ _).symm).trans (law.2.trans (atom em a b))⟩
  obtain_dep ⟨s,hs,read_u⟩ := fc u
  have su : Nu_const_d J (e u) (v s) := by
    intro n hn
    obtain ⟨t,rfl⟩ := eo n
    exact (pair _ _ _).mp (hs t ((em _ _).mpr hn))
  have eq : r (f u) = e u := congrArg e gu
  exact_pack ⟨q,cM,⟨hU,ext⟩,v s,su,eq ▸ push s (f u) read_u⟩

/-- 取真正延拓 ω 尾滤子的内部超滤子，得到弱反向超幂公理。 -/
theorem gh_sg_reverse_ultrapower_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (hM : Gh_family_d (gh_sg_m hw) M.code) :
    ∃ (P : (gh_sg_m hw).world_m) (z : P.zfc_d w) (a U : P.native_l.Domain) (q : SG_set.{u}),
      Gh_family_d (gh_sg_m hw) P.code ∧ P.native_l.IsOmega a ∧ (gh_sg_m hw).ultrapower_d P M z a U q := by
  obtain_dep ⟨cM,_,_⟩ := gh_family_code_l M hM
  have Z := (gh_sg_m hw).models_l cM
  obtain_dep ⟨a,ha⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  obtain_dep ⟨U,hU,_⟩ := FilterZF.uf_omega_l Z ha
  obtain_dep ⟨q,z,h,_⟩ := gh_sg_strong_reverse_ultrapower_l hw M hM a U hU
  exact_pack ⟨M,z,a,U,q,hM,ha,h⟩

end YesMetaZFC.SetTheory.Multiverse
