import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramSource
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree

/-! # 有限值集析取的语法证书

程序的原前缀保留。根表记录每个坐标以前的析取根，跳过的坐标保持旧根，
其余坐标由一个等号及两条或非指令接入。证书只引用程序的实际指令。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sg_or_d / sg_or_m (F r p q) in M using I :=
  ⟪∃ a, Sb_at_d[2] (F, a, p, q) ∧ Sb_at_d[2] (F, r, a, a)⟫

set_predicate Sg_start_d / sg_start_m (F r b) in M using I :=
  ⟪∃ a, Sb_at_d[1] (F, a, b, b) ∧ Sb_at_d[2] (F, r, a, a)⟫

set_predicate Sg_step_d / sg_step_m (D b F i p q) in M using I :=
  ⟪(i ∈ D ∧ Formula.satisfies_extensionalEq_iff_eq(p, q)) ∨
    (i ∉ D ∧ ∃ a, Sb_at_d[1] (F, a, b, i) ∧ Sg_or_d(F, q, p, a))⟫

set_predicate Sg_trace_d / sg_trace_m (D b n m F R r) in M using I :=
  ⟪∃ l, Formula.satisfies_isSuccessor_iff(l, n) ∧ Formula.satisfies_isFunctionFromTo_iff(R, l, m) ∧
    st_entry(n, r, R) ∧ (∃ z a, Formula.satisfies_isEmpty_iff(z) ∧ st_entry(z, a, R) ∧ Sg_start_d(F, a, b)) ∧
    (∀ i ∈ n, ∃ j ∈ l, Formula.satisfies_isSuccessor_iff(j, i) ∧
      ∃ p q, st_entry(i, p, R) ∧ st_entry(j, q, R) ∧ Sg_step_d(D, b, F, i, p, q))⟫

private set_predicate Sg_build_d / sg_build_m (ω D b N F T n) in M using I :=
  ⟪∃ m G U r R, Sfm_d(ω, m, G) ∧ Sb_roots_d(G, m, U) ∧
    Formula.satisfies_isRestriction_iff(F, G, N) ∧ N ⊆ m ∧ T ⊆ U ∧ r ∈ U ∧ Sg_trace_d(D, b, n, m, G, R, r)⟫

theorem Sg_or_d.extend_l {ω n F m G s r p q} (h : Sg_or_d I F r p q) (g : Sbuild_d I ω n F m G s) : Sg_or_d I G r p q :=
  h.elim fun a h => ⟨a, h.1.extend_l I g, h.2.extend_l I g⟩

theorem Sg_start_d.extend_l {ω n F m G s r b} (h : Sg_start_d I F r b) (g : Sbuild_d I ω n F m G s) :
    Sg_start_d I G r b := h.elim fun a h => ⟨a, h.1.extend_l I g, h.2.extend_l I g⟩

private theorem Sg_step_d.extend_l {ω n F m G s D b i p q} (h : Sg_step_d I D b F i p q) (g : Sbuild_d I ω n F m G s) :
    Sg_step_d I D b G i p q :=
  h.elim Or.inl (fun ⟨iD, r, hr, hor⟩ => .inr ⟨iD, r, hr.extend_l I g, hor.extend_l I g⟩)

theorem Sg_trace_d.extend_l {ω m F m' G s D b n R r} (h : Sg_trace_d I D b n m F R r)
    (g : Sbuild_d I ω m F m' G s) : Sg_trace_d I D b n m' G R r := by
  obtain_dep ⟨l, nl, fr, nr, ⟨z, p, ez, zp, start⟩, rows⟩ := h
  refine ⟨l, nl, fr.mono_target_l I g.span, nr, ⟨z, p, ez, zp, start.extend_l I g⟩, fun i hi => ?_⟩
  obtain_dep ⟨j, jl, ij, a, b, ia, jb, op⟩ := rows i hi
  exact ⟨j, jl, ij, a, b, ia, jb, op.extend_l I g⟩

/-- 在任意已有程序之后构造有穷析取，返回可逐行核验的整张根表。 -/
theorem sg_trace_build_l (Z : M.Models ZF) {ω D b N F T n : M.Domain}
    (hw : M.IsOmega ω) (bw : M.mem b ω) (nw : M.mem n ω) (hF : Sfm_d I ω N F) (hT : Sb_roots_d I F N T) :
    ∃ m G U r R, Sbuild_d I ω N F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧
      M.mem r U ∧ Sg_trace_d I D b n m G R r := by
  let k := ZF.modelsKP Z
  let η : Env M 6 := ⟨fun i => [T,F,N,b,D,ω].get i, fun _ => F⟩
  let φ : UnarySchema 6 := {code := closedₛ (sg_build_m (𝒞 := 𝒞) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)}
  have sat i : φ.denote η i ↔ Sg_build_d I ω D b N F T i := readₛ sg_build_sat_l I Z.1 ..
  have ow := hw.isOrdinal k
  have all : ∀ i, M.mem i ω → Sg_build_d I ω D b N F T i := by
    intro j jw
    apply (sat j).mp
    apply hw.induction (fun i => φ.denote η i) (ZF.separation_exists_d Z φ η ω) ?_ ?_ j jw
    · intro z ze
      have zw := num_mem_l Z.1 hw (show Num_d 0 z from ze)
      obtain_dep ⟨l, zl, _⟩ := hw.1.2 z zw
      obtain_dep ⟨a, A, U, s, hU, ts, nU, eq⟩ := sb_atom_build_l I Z hw hF hT 1 (by decide) bw bw
      obtain_dep ⟨m, G, W, t, hW, us, aW, no⟩ := sb_nor_build_l I Z hw s.program hU nU nU
      obtain_dep ⟨R, fr, vals⟩ := ZF.exists_constantFunction Z I (source := l) t.root
      have za := (vals z a).mpr ⟨zl.predecessor_mem,rfl⟩
      refine (sat z).mpr ⟨m, G, W, a, R, t.program, hW, (s.comp I t).cut, (s.comp I t).span,
        fun _ h => us _ (ts _ h), aW, l, zl, fr, za, ⟨z, a, ze, za, N, eq.extend_l I t, no⟩, ?_⟩
      exact fun i iz => (ze i iz).elim
    · intro i iw ih j ij
      obtain_dep ⟨m, G, U, r, R, hG, hU, cut, span, tu, ru, l, il, fr, ir, start, rows⟩ := (sat i).mp ih
      have eq := Structure.SuccessorOf.eq Z.1 il ij
      subst l
      have next : ∃ m' G' U' q, Sbuild_d I ω m G m' G' q ∧ Sb_roots_d I G' m' U' ∧ M.MemberSubset U U' ∧
          M.mem q U' ∧ Sg_step_d I D b G' i r q := by
        by_cases iD : M.mem i D
        · have self : M.IsRestrictionOf I G G m := ⟨hG.2.1.2.1.1, fun k x => ⟨fun kx =>
            ⟨(hG.2.1.2.2 k).mpr ⟨x,kx⟩, kx⟩, And.right⟩⟩
          exact ⟨m, G, U, r, ⟨hG, self, fun _ h => h, hU.1 r ru⟩, hU, fun _ h => h, ru, .inl ⟨iD, rfl⟩⟩
        · obtain_dep ⟨a, A, V, s, hV, uv, ar, eq⟩ := sb_atom_build_l I Z hw hG hU 1 (by decide) bw iw
          obtain_dep ⟨b, B, W, t, hW, vw, wr, no⟩ := sb_nor_build_l I Z hw s.program hV (uv _ ru) ar
          obtain_dep ⟨m', G', U', v, hU', wu, br, yes⟩ := sb_nor_build_l I Z hw t.program hW wr wr
          exact ⟨m', G', U', b, (s.comp I t).comp I v, hU', fun _ h => wu _ (vw _ (uv _ h)), br,
            .inr ⟨iD, m, eq.extend_l I (t.comp I v), a, no.extend_l I v, yes⟩⟩
      obtain_dep ⟨m', G', U', q, g, hU', uu, qu, op⟩ := next
      have old : Sbuild_d I ω N F m G r := ⟨hG, cut, span, hU.1 r ru⟩
      obtain_dep ⟨t, it, tw⟩ := hw.1.2 i iw
      have eq := Structure.SuccessorOf.eq Z.1 it ij
      subst t
      obtain_dep ⟨l, jl, _⟩ := hw.1.2 j tw
      obtain_dep ⟨R', fr', read⟩ := Combinatorics.tr_append_l I k (ow.mem tw) jl (fr.mono_target_l I g.span) g.root
      have incl {i p} (ip : M.PairMember I i p R) := (read i p).mpr (.inl ip)
      obtain_dep ⟨z, u, ez, zu, base⟩ := start
      refine (sat j).mpr ⟨m', G', U', q, R', g.program, hU', (old.comp I g).cut, (old.comp I g).span,
        fun _ h => uu _ (tu _ h), qu, l, jl, fr', (read j q).mpr (.inr ⟨rfl, rfl⟩),
        ⟨z, u, ez, incl zu, base.extend_l I g⟩, ?_⟩
      intro k hk
      rcases (ij k).mp hk with ki | eq
      · obtain_dep ⟨t, tj, kt, p, q, kp, tq, op⟩ := rows k ki
        exact ⟨t, (jl t).mpr (.inl tj), kt, p, q, incl kp, incl tq, op.extend_l I g⟩
      · have e := Z.1.eq_of_same_members k i eq
        subst k
        exact ⟨j, jl.predecessor_mem, ij, r, q, incl ir, (read j q).mpr (.inr ⟨rfl, rfl⟩), op⟩
  obtain_dep ⟨m, G, U, r, R, hG, hU, cut, span, sub, ru, trace⟩ := all n nw
  exact ⟨m, G, U, r, R, ⟨hG, cut, span, hU.1 r ru⟩, hU, sub, ru, trace⟩

theorem sg_or_read_l (Z : M.Models ZF) {ω X R E F n H r p q f : M.Domain}
    (hF : Sfm_d I ω n F) (hH : Seval_d I X R E F n H) (h : Sg_or_d I F r p q) (hf : M.mem f E) :
    Ssat_d I X R E F n r f ↔ (Ssat_d I X R E F n p f ∨ Ssat_d I X R E F n q f) := by
  obtain_dep ⟨a, ha, hr⟩ := h
  rw [sb_at_nor_l I Z hF hH hr hf, sb_at_nor_l I Z hF hH ha hf, or_self]
  exact Classical.not_not

private set_predicate Sg_trace_eval_d / sg_trace_eval_m (D X R E F m V l f x i) in M using I :=
  ⟪i ∈ l → ∀ q, st_entry(i, q, V) →
    (Ssat_d(X, R, E, F, m, q, f) ↔ ∃ j ∈ i, j ∉ D ∧ st_entry(j, x, f))⟫

/-- 任意通过语法核验的根表都读出同一段有限坐标的取值关系。 -/
theorem Sg_trace_d.read_l (Z : M.Models ZF) {ω D b n m F V r : M.Domain}
    (hw : M.IsOmega ω) (nw : M.mem n ω) (hF : Sfm_d I ω m F) (h : Sg_trace_d I D b n m F V r)
    {X R E f x} (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E) (bx : M.PairMember I b x f) :
    Ssat_d I X R E F m r f ↔ ∃ i, M.mem i n ∧ ¬ M.mem i D ∧ M.PairMember I i x f := by
  let k := ZF.modelsKP Z
  let ow := hw.isOrdinal k
  obtain_dep ⟨l, nl, fv, nr, ⟨z, u, ze, zu, a, ha, hu⟩, rows⟩ := h
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z X R E F hF.2.1.1
  let η : Env M 10 := ⟨fun j => [x,f,l,V,m,F,E,R,X,D].get j, fun _ => f⟩
  let φ : UnarySchema 10 := {code := closedₛ (sg_trace_eval_m (𝒞 := 𝒞) (.bound 10) (.bound 9) (.bound 8)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i : φ.denote η i ↔ Sg_trace_eval_d I D X R E F m V l f x i := readₛ sg_trace_eval_sat_l I Z.1 ..
  have all : ∀ i, M.mem i ω → Sg_trace_eval_d I D X R E F m V l f x i := by
    intro j jw
    apply (sat j).mp
    apply hw.induction (fun i => φ.denote η i) (ZF.separation_exists_d Z φ η ω) ?_ ?_ j jw
    · intro e he
      apply (sat e).mpr
      intro _ q eq
      have ez := Z.1.eq_of_same_members e z fun y => iff_of_false (he y) (ze y)
      subst e
      have eq := fv.1.2 z q u eq zu
      subst q
      rw [sb_at_nor_l I Z hF hJ hu hf, sb_at_eq_l I Z hF hJ ha hE hf bx bx, or_self]
      exact iff_of_false (fun h => h rfl) (fun ⟨y, yz, _⟩ => ze y yz)
    · intro i iw ih j ij
      apply (sat j).mpr
      intro jl q jq
      have in' : M.mem i n := ((nl j).mp jl).elim
        (fun jn => (ow.mem nw).transitive j jn i ij.predecessor_mem)
        (fun eq => Z.1.eq_of_same_members j n eq ▸ ij.predecessor_mem)
      obtain_dep ⟨j', _, ij', a, q', ia, jq', op⟩ := rows i in'
      have ej := Structure.SuccessorOf.eq Z.1 ij' ij
      subst j'
      have eq := fv.1.2 j q' q jq' jq
      subst q'
      have old := (sat i).mp ih ((nl i).mpr (.inl in')) a ia
      rcases op with ⟨iD, rfl⟩ | ⟨iD, c, eq, disj⟩
      · refine old.trans ⟨fun ⟨k, ki, hk⟩ => ⟨k, (ij k).mpr (.inl ki), hk⟩, ?_⟩
        rintro ⟨k, kj, kd, kx⟩
        rcases (ij k).mp kj with ki | same
        · exact ⟨k, ki, kd, kx⟩
        · exact (kd (Z.1.eq_of_same_members k i same ▸ iD)).elim
      · obtain_dep ⟨y, _, iy⟩ := ((hE f).mp hf).2.2 i iw
        refine (sg_or_read_l I Z hF hJ disj hf).trans ((or_congr old (sb_at_eq_l I Z hF hJ eq hE hf bx iy)).trans ?_)
        constructor
        · rintro (⟨k, ki, kd, kx⟩ | rfl)
          · exact ⟨k, (ij k).mpr (.inl ki), kd, kx⟩
          · exact ⟨i, ij.predecessor_mem, iD, iy⟩
        · rintro ⟨k, kj, kd, kx⟩
          rcases (ij k).mp kj with ki | same
          · exact .inl ⟨k, ki, kd, kx⟩
          · exact .inr (((hE f).mp hf).1.2 i x y (Z.1.eq_of_same_members k i same ▸ kx) iy)
  balance [all, nl.predecessor_mem]

end YesMetaZFC.SetTheory.Internal
