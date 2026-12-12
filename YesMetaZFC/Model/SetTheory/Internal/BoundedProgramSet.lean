import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramRange

/-! # 有限赋值值集的语法核验

在原程序之后保留有限析取的构造证书，并核验候选集合包含且仅包含有效坐标的值。
共同界使两个全称量词保持有界。 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sg_iff_d / sg_iff_m (F r p q) in M using I :=
  ⟪∃ a b, Sb_and_d(F, a, p, q) ∧ Sb_at_d[2] (F, b, p, q) ∧ Sg_or_d(F, r, a, b)⟫

set_predicate Sg_ball_d / sg_ball_m (F r i j p) in M using I :=
  ⟪∃ a b, Sb_at_d[2] (F, a, p, p) ∧ Sb_bex_d(F, b, i, j, a) ∧ Sb_at_d[2] (F, r, b, b)⟫

set_predicate Sg_bset_d / sg_bset_m (D t n m F V j g r) in M using I :=
  ⟪∃ h a b c d e, Sg_trace_d(D, t, n, m, F, V, h) ∧ Sb_guard_d(F, a, t, g) ∧ Sg_ball_d(F, b, t, j, a) ∧
    Sb_guard_d(F, c, t, j) ∧ Sg_iff_d(F, d, c, h) ∧ Sg_ball_d(F, e, t, g, d) ∧ Sb_and_d(F, r, b, e)⟫

private theorem Sg_iff_d.extend_l {ω n F m G s r p q} (h : Sg_iff_d I F r p q)
    (g : Sbuild_d I ω n F m G s) : Sg_iff_d I G r p q :=
  h.elim fun a h => h.elim fun b h => ⟨a, b, h.1.extend_l I g, h.2.1.extend_l I g, h.2.2.extend_l I g⟩

private theorem Sg_ball_d.extend_l {ω n F m G s r i j p} (h : Sg_ball_d I F r i j p)
    (g : Sbuild_d I ω n F m G s) : Sg_ball_d I G r i j p :=
  h.elim fun a h => h.elim fun b h => ⟨a, b, h.1.extend_l I g, h.2.1.extend_l I g, h.2.2.extend_l I g⟩

theorem Sg_bset_d.extend_l {ω m F m' G s D t n V j b r} (h : Sg_bset_d I D t n m F V j b r)
    (g : Sbuild_d I ω m F m' G s) : Sg_bset_d I D t n m' G V j b r := by
  obtain_dep ⟨p, a, b, c, d, e, h, ha, hb, hc, hd, he, hr⟩ := h
  exact ⟨p, a, b, c, d, e, h.extend_l I g, ha.extend_l I g, hb.extend_l I g, hc.extend_l I g,
    hd.extend_l I g, he.extend_l I g, hr.extend_l I g⟩

private theorem sg_iff_build_l (Z : M.Models ZF) {ω n F T p q} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (hp : M.mem p T) (hq : M.mem q T) :
    ∃ m G r U, Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧ M.mem r U ∧ Sg_iff_d I G r p q := by
  obtain_dep ⟨a, A, r, U, h, hU, tu, rU, both⟩ := sb_and_cert_l I Z hw hF hT hp hq
  obtain_dep ⟨b, B, V, k, hV, uv, aV, neither⟩ := sb_nor_build_l I Z hw h.program hU (tu _ hp) (tu _ hq)
  obtain_dep ⟨c, C, W, l, hW, vw, bW, op⟩ := sb_nor_build_l I Z hw k.program hV (uv _ rU) aV
  obtain_dep ⟨m, G, U', g, hU', wu, cU, yes⟩ := sb_nor_build_l I Z hw l.program hW bW bW
  exact ⟨m, G, c, U', ((h.comp I k).comp I l).comp I g, hU', fun _ hz => wu _ (vw _ (uv _ (tu _ hz))), cU,
    r, a, both.extend_l I ((k.comp I l).comp I g), neither.extend_l I (l.comp I g), b, op.extend_l I g, yes⟩

private theorem sg_ball_build_l (Z : M.Models ZF) {ω n F T p i j} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (hp : M.mem p T) (iw : M.mem i ω) (jw : M.mem j ω) (ne : i ≠ j) :
    ∃ m G r U, Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧ M.mem r U ∧ Sg_ball_d I G r i j p := by
  obtain_dep ⟨a, A, U, h, hU, tu, nU, no⟩ := sb_nor_build_l I Z hw hF hT hp hp
  obtain_dep ⟨b, B, r, V, k, hV, uv, rV, ex⟩ := sb_bex_build_l I Z hw h.program hU nU iw jw ne
  obtain_dep ⟨m, G, W, g, hW, vw, bW, all⟩ := sb_nor_build_l I Z hw k.program hV rV rV
  exact ⟨m, G, b, W, (h.comp I k).comp I g, hW, fun _ hz => vw _ (uv _ (tu _ hz)), bW,
    n, r, no.extend_l I (k.comp I g), ex.extend_l I g, all⟩

/-- 在原程序之后追加值集核验，同时保留可搬运的语法证书。 -/
theorem sg_bset_build_l (Z : M.Models ZF) {ω D t n j g N F T : M.Domain} (hw : M.IsOmega ω)
    (tw : M.mem t ω) (nw : M.mem n ω) (jw : M.mem j ω) (gw : M.mem g ω) (tj : t ≠ j) (tg : t ≠ g)
    (hF : Sfm_d I ω N F) (hT : Sb_roots_d I F N T) :
    ∃ m G U q V, Sbuild_d I ω N F m G q ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧ M.mem q U ∧
      Sg_bset_d I D t n m G V j g q := by
  obtain_dep ⟨m₀, F₀, U₀, h, V, z, hU₀, tu, hU, trace⟩ := sg_trace_build_l I Z (D := D) hw tw nw hF hT
  obtain_dep ⟨m₁, F₁, a, U₁, z₁, hU₁, sub₁, aU, ag⟩ := sb_guard_build_l I Z hw z.program hU₀ tw gw
  obtain_dep ⟨m₂, F₂, b, U₂, z₂, hU₂, sub₂, bU, all₁⟩ := sg_ball_build_l I Z hw z₁.program hU₁ aU tw jw tj
  obtain_dep ⟨m₃, F₃, c, U₃, z₃, hU₃, sub₃, cU, cj⟩ := sb_guard_build_l I Z hw z₂.program hU₂ tw jw
  obtain_dep ⟨m₄, F₄, d, U₄, z₄, hU₄, sub₄, dU, eq⟩ := sg_iff_build_l I Z hw z₃.program hU₃ cU
    (sub₃ _ (sub₂ _ (sub₁ _ hU)))
  obtain_dep ⟨m₅, F₅, e, U₅, z₅, hU₅, sub₅, eU, all₂⟩ := sg_ball_build_l I Z hw z₄.program hU₄ dU tw gw tg
  obtain_dep ⟨m, G, q, U, z₆, hU, sub₆, qU, both⟩ := sb_and_cert_l I Z hw z₅.program hU₅
    (sub₅ _ (sub₄ _ (sub₃ _ bU))) eU
  let g₅ := z₅.comp I z₆
  let g₄ := z₄.comp I g₅
  let g₃ := z₃.comp I g₄
  let g₂ := z₂.comp I g₃
  let g₁ := z₁.comp I g₂
  exact ⟨m, G, U, q, V, z.comp I g₁, hU, fun _ hz => sub₆ _ (sub₅ _ (sub₄ _ (sub₃ _ (sub₂ _ (sub₁ _ (tu _ hz)))))), qU,
    h, a, b, c, d, e, trace.extend_l I g₁, ag.extend_l I g₂, all₁.extend_l I g₃, cj.extend_l I g₄, eq.extend_l I g₅,
    all₂.extend_l I z₆, both⟩

private theorem sg_iff_read_l (Z : M.Models ZF) {ω X R E F n H r p q f : M.Domain}
    (hF : Sfm_d I ω n F) (hH : Seval_d I X R E F n H) (h : Sg_iff_d I F r p q) (hf : M.mem f E) :
    Ssat_d I X R E F n r f ↔ (Ssat_d I X R E F n p f ↔ Ssat_d I X R E F n q f) := by
  obtain_dep ⟨a, b, both, neither, either⟩ := h
  rw [sg_or_read_l I Z hF hH either hf, sb_and_read_l I Z hF hH both hf, sb_at_nor_l I Z hF hH neither hf]
  exact ⟨fun h => h.elim (fun h => ⟨fun _ => h.2, fun _ => h.1⟩)
    (fun h => ⟨fun p => (h (.inl p)).elim, fun q => (h (.inr q)).elim⟩),
    fun h => (Classical.em _).elim (fun p => .inl ⟨p, h.mp p⟩) (fun p => .inr (fun h' => h'.elim p (p ∘ h.mpr)))⟩

private theorem sg_ball_read_l (Z : M.Models ZF) {ω c X A R E F n H r i j p f y : M.Domain}
    (hF : Sfm_d I ω n F) (hH : Seval_d I X R E F n H) (h : Sg_ball_d I F r i j p)
    (hs : Spred_d I c X A R) (tr : M.TransitiveSet X) (hE : M.IsFunctionSpace I E ω X)
    (hf : M.mem f E) (yf : M.PairMember I j y f) :
    Ssat_d I X R E F n r f ↔ ∀ x, M.mem x y → ∀ g, Senv_update_d I f i x g → Ssat_d I X R E F n p g := by
  obtain_dep ⟨a, b, no, ex, all⟩ := h
  have iw := (ex.vars_l I (ZF.modelsKP Z) hF).1
  have cut := tr y (((hE f).mp hf).output_mem_of_pairMember yf)
  rw [sb_at_nor_l I Z hF hH all hf, or_self, sb_bex_read_l I Z hF hH ex hs hE hf yf cut]
  have read x (xy : M.mem x y) g (upd : Senv_update_d I f i x g) :=
    (sb_at_nor_l I Z hF hH no ((hE g).mpr (upd.function_l I ((hE f).mp hf) iw (cut x xy)))).trans
      (not_congr ⟨fun h => h.elim id id, Or.inl⟩)
  exact ⟨fun h x xy g upd => Classical.byContradiction fun h' => h ⟨x, g, xy, upd, (read x xy g upd).mpr h'⟩,
    fun h ⟨x, g, xy, upd, hn⟩ => (read x xy g upd).mp hn (h x xy g upd)⟩

/-- 有界值集测试的真值由其编译证书决定，和选择了哪份有效的证书无关。 -/
theorem Sg_bset_d.read_l (Z : M.Models ZF) {ω D t n m F V j g r : M.Domain} (hw : M.IsOmega ω)
    (tw : M.mem t ω) (nw : M.mem n ω) (jt : M.mem j t) (gt : M.mem g t) (nt : M.MemberSubset n t)
    (hF : Sfm_d I ω m F) (h : Sg_bset_d I D t n m F V j g r) {c X A R E f P b}
    (hs : Spred_d I c X A R) (tr : M.TransitiveSet X) (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E)
    (jf : M.PairMember I j P f) (gf : M.PairMember I g b f) :
    Ssat_d I X R E F m r f ↔ M.MemberSubset P b ∧
      ∀ x, M.mem x b → (M.mem x P ↔ ∃ i, M.mem i n ∧ ¬ M.mem i D ∧ M.PairMember I i x f) := by
  let k := ZF.modelsKP Z
  have ff := (hE f).mp hf
  have pc := tr P (ff.output_mem_of_pairMember jf)
  have bc := tr b (ff.output_mem_of_pairMember gf)
  obtain_dep ⟨p, a, u, d, e, v, range, ag, all₁, dj, same, all₂, both⟩ := h
  obtain_dep ⟨H, hH⟩ := seval_exists_l I Z X R E F hF.2.1.1
  have xv {x} {s} (h : Senv_update_d I f t x s) := (h.2 t x).mpr (.inl ⟨rfl, rfl⟩)
  have gs {x} {s} (h : Senv_update_d I f t x s) := (h.agree_l I (KP.mem_irrefl_d k t) g b gt).mp gf
  have js {x} {s} (h : Senv_update_d I f t x s) := (h.agree_l I (KP.mem_irrefl_d k t) j P jt).mp jf
  have read₁ x (xp : M.mem x P) s (upd : Senv_update_d I f t x s) :
      Ssat_d I X R E F m a s ↔ M.mem x b :=
    sb_guard_read_l I Z hF hH ag hs hE ((hE s).mpr (upd.function_l I ff tw (pc x xp))) (xv upd) (gs upd)
  have read₂ x (xb : M.mem x b) s (upd : Senv_update_d I f t x s) :
      Ssat_d I X R E F m e s ↔ (M.mem x P ↔ ∃ i, M.mem i n ∧ ¬ M.mem i D ∧ M.PairMember I i x f) := by
    have hE' := (hE s).mpr (upd.function_l I ff tw (bc x xb))
    refine (sg_iff_read_l I Z hF hH same hE').trans (iff_congr
      (sb_guard_read_l I Z hF hH dj hs hE hE' (xv upd) (js upd)) ((range.read_l I Z hw nw hF hE hE' (xv upd)).trans ?_))
    exact exists_congr fun i => and_congr_right fun in' => and_congr_right fun _ =>
      (upd.agree_l I (KP.mem_irrefl_d k t) i x (nt i in')).symm
  refine (sb_and_read_l I Z hF hH both hf).trans (and_congr ?_ ?_)
  · refine (sg_ball_read_l I Z hF hH all₁ hs tr hE hf jf).trans ⟨?_, fun h x xp s upd => (read₁ x xp s upd).mpr (h x xp)⟩
    intro h x xp
    obtain_dep ⟨s, upd, _⟩ := senv_update_exists_l I Z ff tw (pc x xp)
    exact (read₁ x xp s upd).mp (h x xp s upd)
  · refine (sg_ball_read_l I Z hF hH all₂ hs tr hE hf gf).trans ⟨?_, fun h x xb s upd => (read₂ x xb s upd).mpr (h x xb)⟩
    intro h x xb
    obtain_dep ⟨s, upd, _⟩ := senv_update_exists_l I Z ff tw (bc x xb)
    exact (read₂ x xb s upd).mp (h x xb s upd)

end YesMetaZFC.SetTheory.Internal
