import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.SetImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite

/-! # 相对 Jensen 层中的有限赋值空间

把旧函数添上末坐标即可得到后继长度的全部函数。有限次闭包扩张先界住
所有添点结果，然后用有界分离取得精确函数空间。长度归纳在原模型的 ω 上。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Ra_fs_append_d / ra_fs_append_m (n f g x) in M :=
  ⟪f ⊆ g ∧ ∃ p ∈ g, kpair0_sat_l(p, n, x) ∧
    ∀ a ∈ g, a ∈ f ∨ Formula.satisfies_extensionalEq_iff_eq(a, p)⟫

theorem ra_fs_append_delta_l {d} (n f g x : Term d) : (ra_fs_append_m n f g x).IsDelta0 :=
  .conj (.atom ..) (.existsMem _ (.conj (kpair0_delta_l ..) (.forallMem _ (.disj (.mem ..) (.atom ..)))))

theorem Ra_fs_append_d.mem_l {n f g x p : M.Domain} (h : Ra_fs_append_d n f g x) (hp : KPair_d M p n x)
    (ext : Extensional M) (a : M.Domain) : M.mem a g ↔ M.mem a f ∨ a = p := by
  obtain_dep ⟨sub, q, qg, tag, cov⟩ := h
  have eq := kpair_unique_l M ext tag hp
  subst q
  exact ⟨cov a, fun h => h.elim (sub a) (fun e => e.symm ▸ qg)⟩

theorem Ra_fs_append_d.entry_l (e : Extensional M) {n f g x i y : M.Domain} (h : Ra_fs_append_d n f g x) :
    Rd_entry_d i y g ↔ Rd_entry_d i y f ∨ i = n ∧ y = x := by
  have data := h
  obtain_dep ⟨_,p,pg,tag,_⟩ := data
  refine ⟨?_,fun h' => h'.elim (fun ⟨q,hq,qf⟩ => ⟨q,hq,(h.mem_l tag e q).mpr (.inl qf)⟩)
    (fun ⟨hi,hy⟩ => hi.symm ▸ hy.symm ▸ ⟨p,tag,pg⟩)⟩
  rintro ⟨q,hq,qg⟩
  exact ((h.mem_l tag e q).mp qg).elim (fun qf => .inl ⟨q,hq,qf⟩) (fun eq => .inr (kpair_injective_l M (eq ▸ hq) tag))

theorem ra_fs_append_of_l (k : M.Models KP) {n f g x : M.Domain}
    (ff : M.IsSetRelation (kp_pair_l k) f) (fg : M.IsSetRelation (kp_pair_l k) g)
    (app : ∀ i y, Rd_entry_d i y g ↔ Rd_entry_d i y f ∨ i = n ∧ y = x) : Ra_fs_append_d n f g x := by
  obtain_dep ⟨p,tag,pg⟩ := (app n x).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨?_,p,pg,tag,?_⟩
  · intro q qf
    obtain_dep ⟨i,y,hq⟩ := ff q qf
    obtain_dep ⟨v,hv,vg⟩ := (app i y).mpr (.inl ⟨q,hq,qf⟩)
    exact kpair_unique_l M k.1 hv hq ▸ vg
  · intro q qg
    obtain_dep ⟨i,y,hq⟩ := fg q qg
    rcases (app i y).mp ⟨q,hq,qg⟩ with ⟨v,hv,vf⟩ | ⟨rfl,rfl⟩
    · exact .inl (kpair_unique_l M k.1 hv hq ▸ vf)
    · exact .inr (kpair_unique_l M k.1 hq tag)

theorem ra_fs_append_decomp_l (Z : M.Models ZF) {n s X f : M.Domain} (hs : M.SuccessorOf s n)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f s X) :
    ∃ g x, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g n X ∧ M.mem x X ∧ Ra_fs_append_d n g f x := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨g, cut⟩ := ZF.exists_restriction Z I f n
  obtain_dep ⟨x, hx, nx⟩ := hf.2.2 n hs.predecessor_mem
  obtain_dep ⟨p, tag, pf⟩ := nx
  have sub : M.MemberSubset g f := by
    intro a ha
    obtain_dep ⟨i, y, code⟩ := cut.1 a ha
    obtain_dep ⟨q, code', qf⟩ := ((cut.2 i y).mp ⟨a, code, ha⟩).2
    exact I.unique code' code ▸ qf
  refine ⟨g, x, cut.isSetFunctionFromTo hf (fun a ha => (hs a).mpr (.inl ha)), hx, sub, p, pf, tag, ?_⟩
  intro a ha
  obtain_dep ⟨i, y, code⟩ := hf.1.1 a ha
  have edge : M.PairMember I i y f := ⟨a, code, ha⟩
  rcases (hs i).mp (hf.input_mem_of_pairMember edge) with in' | eq
  · obtain_dep ⟨q, tag', qg⟩ := (cut.2 i y).mpr ⟨in', edge⟩
    exact .inl (I.unique tag' code ▸ qg)
  · have eq := Z.1.eq_of_same_members i n eq
    subst i
    have eq := hf.1.2 n y x edge ⟨p, tag, pf⟩
    exact .inr (I.unique (eq ▸ code) tag)

/-- 原层包含任意内部有限长度、取值于该层一个成员的完整函数空间。 -/
theorem ja_finite_space_l (Z : M.Models ZF) {ω A α C X n : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hx : M.mem X C) (hn : M.mem n ω) :
    ∃ E, M.mem E C ∧ M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E n X := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have nt b (hb : M.mem b ω) : M.mem b C := ja_natural_mem_l Z hC hx ((nat b).mp ((hw'.eq_l Z.1 hw).symm ▸ hb))
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.isFunctionSpace kpair_convention_l .newest (.bound 1) (.bound 2)) }
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => C), fun _ => C⟩
  have sat b : φ.denote ρ b ↔ ∃ E, M.mem E C ∧ M.IsFunctionSpace I E b X := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_isFunctionSpace_iff I Z.1]; rfl
  refine (sat n).mp (hw.induction _ (ZF.separation_exists_d Z φ ρ ω) ?_ ?_ n hn)
  · intro e he
    have ec := ja_natural_mem_l Z hC hx (KP.n0_empty_l he)
    obtain_dep ⟨E, hE, prop⟩ := cl.exists_l k .pair ec ec ec
    refine (sat e).mpr ⟨E, hE, fun f => (prop f).trans ?_⟩
    exact ⟨fun h => (h.elim id id : f = e).symm ▸
      ⟨(Structure.IsSequenceOfLength.empty I he).2.1, (Structure.IsSequenceOfLength.empty I he).2.2,
        fun _ h => (he _ h).elim⟩, fun h => .inl (Z.1.eq_of_empty_l (fun p hp => by
      obtain_dep ⟨i, y, iy⟩ := h.1.1 p hp
      exact he i (h.input_mem_of_pairMember ⟨p, iy, hp⟩)) he)⟩
  · intro b bw ih s bs
    apply (sat s).mpr
    obtain_dep ⟨E, ec, space⟩ := (sat b).mp ih
    have sw : M.mem s ω := by
      obtain_dep ⟨s', hs', hs⟩ := hw.1.2 b bw
      exact hs'.eq Z.1 bs ▸ hs
    let L : List {u // M.mem u C} := [⟨X, hx⟩, ⟨b, nt b bw⟩, ⟨s, nt s sw⟩]
    obtain_dep ⟨U₀, u₀c, tu₀, eU₀⟩ := ja_transitive_enclosure_l Z hC ec
    obtain_dep ⟨U, uc, tu, sub, hU⟩ := rd_finite_enclosed_l k cl u₀c tu₀ (L.map Subtype.val) (by
      intro a ha
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      exact ja_transitive_enclosure_l Z hC u.property)
    have expand {V : M.Domain} (vc : M.mem V C) (tv : M.TransitiveSet V) :
        ∃ W, M.mem W C ∧ M.TransitiveSet W ∧ M.MemberSubset V W ∧ Rd_step_d V W := by
      obtain_dep ⟨W, hW⟩ := rd_step_exists_l k V
      exact ⟨W, rd_step_closed_l k cl vc tv hW, rd_step_transitive_l Z.1 tv hW, fun x hx => (hW x).mpr (.inl hx), hW⟩
    obtain_dep ⟨U₁, u₁c, tu₁, l₁, st₁⟩ := expand uc tu
    obtain_dep ⟨U₂, u₂c, tu₂, l₂, st₂⟩ := expand u₁c tu₁
    obtain_dep ⟨U₃, u₃c, tu₃, l₃, st₃⟩ := expand u₂c tu₂
    obtain_dep ⟨V, vc, tv, l₄, st₄⟩ := expand u₃c tu₃
    have gen {Y W a b c v} (hs : Rd_step_d Y W) (f : Rd_sym)
        (ha : M.mem a Y) (hb : M.mem b Y) (hc : M.mem c Y) (val : Rd_fun_d f a b c v) : M.mem v W :=
      (hs v).mpr (.inr ⟨f, a, b, c, ha, hb, hc, val⟩)
    have all f (hf : M.IsSetFunctionFromTo I f s X) : M.mem f V := by
      obtain_dep ⟨g, x, hg, hx', ins⟩ := ra_fs_append_decomp_l Z bs hf
      have gE := (space g).mpr hg
      have gU := tu E (sub E eU₀) g gE
      have bU := hU b (by simp [L])
      have xU := tu X (hU X (by simp [L])) x hx'
      obtain_dep ⟨p, bp⟩ := I.total b x
      have p₁ := gen st₁ .opair bU xU bU (rd_opair_value_l Z.1 bp)
      obtain_dep ⟨P, pP⟩ := KP.exists_pair k p p
      have p₂ := gen st₂ .pair p₁ p₁ p₁ pP
      obtain_dep ⟨Q, qQ⟩ := KP.exists_pair k g P
      have q₃ := gen st₃ .pair (l₂ g (l₁ g gU)) p₂ p₂ qQ
      have read := ins.mem_l bp Z.1
      exact gen st₄ .union q₃ q₃ q₃ (fun a => (read a).trans ⟨fun ha => ha.elim
        (fun ha => ⟨g, (qQ g).mpr (.inl rfl), ha⟩)
        (fun eq => ⟨P, (qQ P).mpr (.inr rfl), (pP a).mpr (.inl eq)⟩),
        fun ⟨u, uQ, au⟩ => ((qQ u).mp uQ).elim (fun eq => .inl (eq ▸ au))
          (fun eq => .inr (((pP a).mp (eq ▸ au)).elim id id))⟩)
    have lift a (ha : M.mem a U) := l₄ a (l₃ a (l₂ a (l₁ a ha)))
    let ψ : Delta0UnarySchema 2 := {
      code := closedₛ fn0_m (.bound 1) (.bound 2) .newest
      delta0 := deltaₛ fn0_delta_l .. }
    let η : Env M 2 := ⟨Fin.cases s (fun _ => X), fun _ => C⟩
    have vpar : ∀ j, M.mem (η.bound j) V := Fin.cases (lift s (hU s (by simp [L])))
      (fun _ => lift X (hU X (by simp [L])))
    obtain_dep ⟨F, fc, spec⟩ := rd_bounded_filter_l k cl tr vc tv ψ η
      (fun j => ⟨tr V vc _ (vpar j), tv _ (vpar j)⟩)
    have r f : ψ.toUnarySchema.denote η f ↔ Fn0_d s X f := by
      simp only [ψ, schema_read, fn0_sat_l Z.1]; rfl
    exact ⟨F, fc, fun f => (spec f).trans ⟨fun h => fn0_function_l k ((r f).mp h.2),
      fun h => ⟨all f h, (r f).mpr (fn0_of_function_l k h)⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
