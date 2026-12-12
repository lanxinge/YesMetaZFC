import YesMetaZFC.Model.SetTheory.Internal.BoundedProgram

/-! # 有界公式的实际指令构造 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem sb_empty_l (k : M.Models KP) {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ z, Sfm_d I ω z z ∧ Sb_roots_d I z z z := by
  obtain_dep ⟨z, ze⟩ := KP.exists_empty k
  exact ⟨z, ⟨num_mem_l k.1 hw (show Num_d 0 z from ze), Structure.IsSequenceOfLength.empty I ze,
    fun _ _ h => h.elim fun p hp => (ze p hp.2).elim⟩, fun _ h => h, fun x hx => (ze x hx).elim⟩

theorem Sb_at_d.extend_l {k ω n F m G s r i j} (h : Sb_at_d I k F r i j)
    (g : Sbuild_d I ω n F m G s) : Sb_at_d I k G r i j :=
  h.elim fun c h => ⟨c, ((g.cut.2 r c).mp h.1).2, h.2⟩

theorem Sb_and_d.extend_l {ω n F m G s r p q} (h : Sb_and_d I F r p q)
    (g : Sbuild_d I ω n F m G s) : Sb_and_d I G r p q := by
  obtain_dep ⟨a, b, ha, hb, hr⟩ := h
  exact ⟨a, b, ha.extend_l I g, hb.extend_l I g, hr.extend_l I g⟩

theorem Sb_guard_d.extend_l {ω n F m G s r i j} (h : Sb_guard_d I F r i j)
    (g : Sbuild_d I ω n F m G s) : Sb_guard_d I G r i j := by
  obtain_dep ⟨p, a, b, hp, ha, hb, hr⟩ := h
  exact ⟨p, a, b, hp.extend_l I g, ha.extend_l I g, hb.extend_l I g, hr.extend_l I g⟩

theorem Sb_bex_d.extend_l {ω n F m G s r i j q} (h : Sb_bex_d I F r i j q)
    (g : Sbuild_d I ω n F m G s) : Sb_bex_d I G r i j q :=
  ⟨h.1, h.2.1, h.2.2.elim fun b h => h.elim fun a h =>
    ⟨b, a, h.1.extend_l I g, h.2.1.extend_l I g, h.2.2.extend_l I g⟩⟩

private theorem Sb_node_d.extend_l {ω n F m G s T U r} (h : Sb_node_d I F T r)
    (g : Sbuild_d I ω n F m G s) (sub : M.MemberSubset T U) : Sb_node_d I G U r := by
  rcases h with ⟨i, j, e⟩ | ⟨i, j, e⟩ | ⟨p, hp, q, hq, e⟩ | ⟨i, j, q, hq, ne, lt, b, p, e, hb, hp⟩
  · exact .inl ⟨i, j, e.extend_l I g⟩
  · exact .inr (.inl ⟨i, j, e.extend_l I g⟩)
  · exact .inr (.inr (.inl ⟨p, sub p hp, q, sub q hq, e.extend_l I g⟩))
  · exact .inr (.inr (.inr ⟨i, j, q, sub q hq, ne, lt, b, p, e.extend_l I g,
      hb.extend_l I g, hp.extend_l I g⟩))

theorem Sb_roots_d.extend_l {ω n F m G r T} (h : Sb_roots_d I F n T)
    (g : Sbuild_d I ω n F m G r) : Sb_roots_d I G m T :=
  ⟨fun x hx => g.span x (h.1 x hx), fun x hx => (h.2 x hx).extend_l I g (fun _ h => h)⟩

private theorem sb_mark_l (K : M.Models KP) {ω n F m G r T}
    (h : Sb_roots_d I F n T) (g : Sbuild_d I ω n F m G r) (e : Sb_node_d I G T r) :
    ∃ U, Sb_roots_d I G m U ∧ M.MemberSubset T U ∧ M.mem r U := by
  obtain_dep ⟨U, hU⟩ := KP.exists_insert K T r
  have sub x (hx : M.mem x T) := (hU x).mpr (.inl hx)
  refine ⟨U, ⟨fun x hx => ((hU x).mp hx).elim (fun hx => g.span x (h.1 x hx))
    (fun eq => eq.symm ▸ g.root), ?_⟩, sub, (hU r).mpr (.inr rfl)⟩
  intro x hx
  rcases (hU x).mp hx with hx | rfl
  · exact (h.2 x hx).extend_l I g sub
  · rcases e with e | e | ⟨p, hp, q, hq, e⟩ | ⟨i, j, q, hq, e⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl ⟨p, sub p hp, q, sub q hq, e⟩))
    · exact .inr (.inr (.inr ⟨i, j, q, sub q hq, e⟩))

theorem sb_at_append_l (Z : M.Models ZF) {ω n F i j} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (k : Nat) (hk : k < 4) (ref : Sref_d k ω n i j) :
    ∃ m G, Sbuild_d I ω n F m G n ∧ Sb_at_d I k G n i j := by
  obtain_dep ⟨c, hc⟩ := sop_exists_l I (ZF.modelsKP Z) k i j
  have valid : Sfm_node_d I ω n c := by
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact .inl ⟨i, j, hc, ref⟩
    · exact .inr (.inl ⟨i, j, hc, ref⟩)
    · exact .inr (.inr (.inl ⟨i, j, hc, ref⟩))
    · exact .inr (.inr (.inr ⟨i, j, hc, ref⟩))
  obtain_dep ⟨m, G, g, hm⟩ := sfm_node_build_l I Z hw hF valid
  exact ⟨m, G, g, c, hm, hc⟩

theorem sb_atom_build_l (Z : M.Models ZF) {ω n F T i j} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (k : Nat) (hk : k < 2) (hi : M.mem i ω) (hj : M.mem j ω) :
    ∃ m G U, Sbuild_d I ω n F m G n ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧
      M.mem n U ∧ Sb_at_d I k G n i j := by
  have kind : k = 0 ∨ k = 1 := by omega
  have ref : Sref_d k ω n i j := by rcases kind with rfl | rfl <;> exact ⟨hi, hj⟩
  obtain_dep ⟨m, G, g, e⟩ := sb_at_append_l I Z hw hF k (by omega) ref
  have node : Sb_node_d I G T n := by
    rcases kind with rfl | rfl
    · exact .inl ⟨i, j, e⟩
    · exact .inr (.inl ⟨i, j, e⟩)
  obtain_dep ⟨U, hU, sub, hn⟩ := sb_mark_l I (ZF.modelsKP Z) hT g node
  exact ⟨m, G, U, g, hU, sub, hn, e⟩

theorem sb_nor_build_l (Z : M.Models ZF) {ω n F T p q} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (hp : M.mem p T) (hq : M.mem q T) :
    ∃ m G U, Sbuild_d I ω n F m G n ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧
      M.mem n U ∧ Sb_at_d I 2 G n p q := by
  obtain_dep ⟨m, G, g, e⟩ := sb_at_append_l I Z hw hF 2 (by decide) ⟨hT.1 p hp, hT.1 q hq⟩
  obtain_dep ⟨U, hU, sub, hn⟩ := sb_mark_l I (ZF.modelsKP Z) hT g (.inr (.inr (.inl ⟨p, hp, q, hq, e⟩)))
  exact ⟨m, G, U, g, hU, sub, hn, e⟩

theorem sb_not_l (Z : M.Models ZF) {ω n F T p} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (hp : M.mem p T) :
    ∃ m G U, Sbuild_d I ω n F m G n ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧ M.mem n U ∧
      ∀ X R E f, M.mem f E → (Ssat_d I X R E G m n f ↔ ¬ Ssat_d I X R E F n p f) := by
  obtain_dep ⟨m, G, U, a, hU, sub, hr, op⟩ := sb_nor_build_l I Z hw hF hT hp hp
  refine ⟨m, G, U, a, hU, sub, hr, fun X R E f hf => ?_⟩
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z X R E G a.program.2.1.1
  rw [sb_at_nor_l I Z a.program hJ op hf, or_self, ← a.sat_l I Z hF (hT.1 p hp) X R E f]

theorem sb_or_l (Z : M.Models ZF) {ω n F T p q} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (hp : M.mem p T) (hq : M.mem q T) :
    ∃ m G r U, Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧ M.mem r U ∧
      ∀ X R E f, M.mem f E → (Ssat_d I X R E G m r f ↔ Ssat_d I X R E F n p f ∨ Ssat_d I X R E F n q f) := by
  obtain_dep ⟨m, G, U, a, hU, sub, hr, op⟩ := sb_nor_build_l I Z hw hF hT hp hq
  obtain_dep ⟨l, H, V, b, hV, sub', hr', read⟩ := sb_not_l I Z hw a.program hU hr
  refine ⟨l, H, m, V, a.comp I b, hV, fun x hx => sub' x (sub x hx), hr', fun X R E f hf => ?_⟩
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z X R E G a.program.2.1.1
  rw [read X R E f hf, sb_at_nor_l I Z a.program hJ op hf,
    ← a.sat_l I Z hF (hT.1 p hp) X R E f, ← a.sat_l I Z hF (hT.1 q hq) X R E f]
  exact Classical.not_not

theorem sb_and_cert_l (Z : M.Models ZF) {ω n F T p q} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (hp : M.mem p T) (hq : M.mem q T) :
    ∃ m G r U, Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧
      M.mem r U ∧ Sb_and_d I G r p q := by
  obtain_dep ⟨m, G, U, a, hU, sub, hr, hp'⟩ := sb_nor_build_l I Z hw hF hT hp hp
  obtain_dep ⟨l, H, V, b, hV, sub', hr', hq'⟩ := sb_nor_build_l I Z hw a.program hU (sub q hq) (sub q hq)
  obtain_dep ⟨s, J, W, d, hW, sub'', hs, op⟩ := sb_nor_build_l I Z hw b.program hV (sub' n hr) hr'
  exact ⟨s, J, l, W, (a.comp I b).comp I d, hW, fun x hx => sub'' x (sub' x (sub x hx)), hs,
    n, m, hp'.extend_l I (b.comp I d), hq'.extend_l I d, op⟩

theorem sb_and_l (Z : M.Models ZF) {ω n F T p q} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (hp : M.mem p T) (hq : M.mem q T) :
    ∃ m G r U, Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧ M.mem r U ∧
      ∀ X R E f, M.mem f E → (Ssat_d I X R E G m r f ↔ Ssat_d I X R E F n p f ∧ Ssat_d I X R E F n q f) := by
  obtain_dep ⟨m, G, r, U, g, hU, sub, hr, op⟩ := sb_and_cert_l I Z hw hF hT hp hq
  refine ⟨m, G, r, U, g, hU, sub, hr, fun X R E f hf => ?_⟩
  obtain_dep ⟨Y, hY⟩ := seval_exists_l I Z X R E G g.program.2.1.1
  exact (sb_and_read_l I Z g.program hY op hf).trans
    (and_congr (g.sat_l I Z hF (hT.1 p hp) X R E f).symm (g.sat_l I Z hF (hT.1 q hq) X R E f).symm)

theorem sb_iff_l (Z : M.Models ZF) {ω n F T p q} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (hp : M.mem p T) (hq : M.mem q T) :
    ∃ m G r U, Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧ M.mem r U ∧
      ∀ X R E f, M.mem f E → (Ssat_d I X R E G m r f ↔ (Ssat_d I X R E F n p f ↔ Ssat_d I X R E F n q f)) := by
  obtain_dep ⟨m, G, r, U, a, hU, sub, hr, both⟩ := sb_and_l I Z hw hF hT hp hq
  obtain_dep ⟨l, H, s, V, b, hV, sub', hs, either⟩ := sb_or_l I Z hw a.program hU (sub p hp) (sub q hq)
  obtain_dep ⟨j, J, W, d, hW, sub'', hj, neither⟩ := sb_not_l I Z hw b.program hV hs
  obtain_dep ⟨t, S, z, Q, g, hQ, sq, hz, read⟩ := sb_or_l I Z hw d.program hW (sub'' r (sub' r hr)) hj
  refine ⟨t, S, z, Q, ((a.comp I b).comp I d).comp I g, hQ,
    fun x hx => sq x (sub'' x (sub' x (sub x hx))), hz, fun X R E f hf => ?_⟩
  rw [read X R E f hf, ← (b.comp I d).sat_l I Z a.program a.root X R E f, both X R E f hf,
    neither X R E f hf, either X R E f hf, ← a.sat_l I Z hF (hT.1 p hp) X R E f,
    ← a.sat_l I Z hF (hT.1 q hq) X R E f]
  classical
  exact ⟨fun h => h.elim (fun h => ⟨fun _ => h.2, fun _ => h.1⟩)
    (fun h => ⟨fun p => (h (.inl p)).elim, fun q => (h (.inr q)).elim⟩),
    fun h => (Classical.em _).elim (fun p => .inl ⟨p, h.mp p⟩) (fun p => .inr (fun h' => h'.elim p (p ∘ h.mpr)))⟩

/-- 真隶属原子由关系边与不等号共同判别，其每一行都有有界标记。 -/
theorem sb_guard_build_l (Z : M.Models ZF) {ω n F T i j} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hT : Sb_roots_d I F n T) (hi : M.mem i ω) (hj : M.mem j ω) : ∃ m G r U,
    Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧
      M.mem r U ∧ Sb_guard_d I G r i j := by
  obtain_dep ⟨a, A, P, h, hP, s, hnP, hn⟩ := sb_atom_build_l I Z hw hF hT 0 (by decide) hi hj
  obtain_dep ⟨b, B, Q, g, hQ, t, haQ, ha⟩ := sb_nor_build_l I Z hw h.program hP hnP hnP
  obtain_dep ⟨c, C, V, v, hV, sub, hbV, hb⟩ := sb_atom_build_l I Z hw g.program hQ 1 (by decide) hi hj
  obtain_dep ⟨m, G, U, w, hU, u, hcU, hc⟩ := sb_nor_build_l I Z hw v.program hV (sub a haQ) hbV
  exact ⟨m, G, c, U, ((h.comp I g).comp I v).comp I w, hU,
    fun x hx => u x (sub x (t x (s x hx))), hcU, n, a, b,
    hn.extend_l I ((g.comp I v).comp I w), ha.extend_l I (v.comp I w), hb.extend_l I w, hc⟩

private theorem sb_and_build_l (Z : M.Models ZF) {ω n F p q} (hw : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (hp : M.mem p n) (hq : M.mem q n) : ∃ m G r, Sbuild_d I ω n F m G r ∧ Sb_and_d I G r p q := by
  obtain_dep ⟨a, A, h, hn⟩ := sb_at_append_l I Z hw hF 2 (by decide) ⟨hp, hp⟩
  obtain_dep ⟨b, B, g, ha⟩ := sb_at_append_l I Z hw h.program 2 (by decide) ⟨h.span q hq, h.span q hq⟩
  obtain_dep ⟨m, G, v, hb⟩ := sb_at_append_l I Z hw g.program 2 (by decide) ⟨g.span n h.root, g.root⟩
  exact ⟨m, G, b, (h.comp I g).comp I v, n, a, hn.extend_l I (g.comp I v), ha.extend_l I v, hb⟩

/-- 追加一个有界存在式，保留旧公式行并给出新的实际标记集。 -/
theorem sb_bex_build_l (Z : M.Models ZF) {ω n F T i j q} (hw : M.IsOmega ω)
    (hF : Sfm_d I ω n F) (hT : Sb_roots_d I F n T) (hq : M.mem q T)
    (hi : M.mem i ω) (hj : M.mem j ω) (ne : i ≠ j) : ∃ m G r U,
      Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧
        M.mem r U ∧ Sb_bex_d I G r i j q := by
  obtain_dep ⟨a, A, p, _, h, _, _, _, hp⟩ := sb_guard_build_l I Z hw hF hT hi hj
  obtain_dep ⟨b, B, s, g, hs⟩ := sb_and_build_l I Z hw h.program h.root (h.span q (hT.1 q hq))
  obtain_dep ⟨m, G, v, hb⟩ := sb_at_append_l I Z hw g.program 3 (by decide) ⟨hi, g.root⟩
  have w := (h.comp I g).comp I v
  have bex : Sb_bex_d I G b i j q :=
    ⟨ne, (h.comp I g).span q (hT.1 q hq), s, p, hb, hs.extend_l I v, hp.extend_l I (g.comp I v)⟩
  obtain_dep ⟨U, hU, sub, hbU⟩ := sb_mark_l I (ZF.modelsKP Z) hT w (.inr (.inr (.inr ⟨i, j, q, hq, bex⟩)))
  exact ⟨m, G, b, U, w, hU, sub, hbU, bex⟩

/-- 有界全称式读遍实际界集的每个成员，赋值只更新所绑定的坐标。 -/
theorem sb_ball_l (Z : M.Models ZF) {ω n F T i j q} (hw : M.IsOmega ω)
    (hF : Sfm_d I ω n F) (hT : Sb_roots_d I F n T) (hq : M.mem q T)
    (hi : M.mem i ω) (hj : M.mem j ω) (ne : i ≠ j) :
    ∃ m G r U, Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧ M.mem r U ∧
      ∀ {c X A R E f y}, Spred_d I c X A R → M.TransitiveSet X → M.IsFunctionSpace I E ω X →
        M.mem f E → M.PairMember I j y f →
        (Ssat_d I X R E G m r f ↔
          ∀ x, M.mem x y → ∀ g, Senv_update_d I f i x g → Ssat_d I X R E F n q g) := by
  obtain_dep ⟨m, G, U, a, hU, sub, hr, no⟩ := sb_not_l I Z hw hF hT hq
  obtain_dep ⟨l, H, s, V, b, hV, sub', hs, op⟩ := sb_bex_build_l I Z hw a.program hU hr hi hj ne
  obtain_dep ⟨t, S, Q, d, hQ, sub'', ht, read⟩ := sb_not_l I Z hw b.program hV hs
  refine ⟨t, S, l, Q, (a.comp I b).comp I d, hQ, fun x hx => sub'' x (sub' x (sub x hx)), ht,
    fun {c X A R E f y} model tr hE hf hy => ?_⟩
  have fn := (hE f).mp hf
  have cut := tr y (fn.output_mem_of_pairMember hy)
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z X R E H b.program.2.1.1
  rw [read X R E f hf, sb_bex_read_l I Z b.program hJ op model hE hf hy cut]
  have old {x g} (hx : M.mem x y) (hg : Senv_update_d I f i x g) :
      Ssat_d I X R E H l n g ↔ ¬ Ssat_d I X R E F n q g :=
    (b.sat_l I Z a.program a.root X R E g).symm.trans
      (no X R E g ((hE g).mpr (hg.function_l I fn hi (cut x hx))))
  exact ⟨fun hn x hx g hg => Classical.byContradiction (fun no => hn ⟨x, g, hx, hg, (old hx hg).mpr no⟩),
    fun h ⟨x, g, hx, hg, bad⟩ => (old hx hg).mp bad (h x hx g hg)⟩

/-- 产生一个实在的等号公式码，作为有界语法和投影定义的基本实例。 -/
theorem sb_eq_formula_l (Z : M.Models ZF) {ω i j} (hw : M.IsOmega ω) (hi : M.mem i ω) (hj : M.mem j ω) :
    ∃ a n F r, Sb_formula_d I ω a n F r ∧ Sb_at_d I 1 F r i j := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨o, ho⟩ := KP.exists_empty K
  have hF : Sfm_d I ω o o := ⟨num_mem_l Z.1 hw (show Num_d 0 o from ho),
    Structure.IsSequenceOfLength.empty I ho, fun _ _ h => h.elim fun p hp => (ho p hp.2).elim⟩
  obtain_dep ⟨n, F, T, h, hT, _, hoT, e⟩ := sb_atom_build_l I Z hw hF
    (T := o) ⟨fun x hx => (ho x hx).elim, fun x hx => (ho x hx).elim⟩ 1 (by decide) hi hj
  obtain_dep ⟨a, ha⟩ := I.total F o
  exact ⟨a, n, F, o, ⟨⟨ha, h.program, h.root⟩, T, hT, hoT⟩, e⟩

end YesMetaZFC.SetTheory.Internal
