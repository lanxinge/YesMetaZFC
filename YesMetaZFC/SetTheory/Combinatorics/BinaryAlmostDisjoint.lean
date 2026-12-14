import YesMetaZFC.SetTheory.Descriptive.Coding.Prefix
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.Arithmetic.PowerSet
import YesMetaZFC.SetTheory.Combinatorics.Distributivity

/-! # 任意无限自然数集上的二叉前缀 AD 族 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fe_prefix_code_d / fe_prefix_code_m (D f b n x) in M using I :=
  ⟪∃ s, Formula.satisfies_isFunctionFromTo_iff(s, n, D) ∧ Formula.satisfies_isRestriction_iff(s, b, n) ∧
    Formula.satisfies_orderedPairMem_iff(s, x, f)⟫

private set_predicate Fe_prefix_image_d / fe_prefix_image_m (f b x) in M using I :=
  ⟪∃ s, s ⊆ b ∧ Formula.satisfies_orderedPairMem_iff(s, x, f)⟫

private set_predicate Fe_branch_codes_d / fe_branch_codes_m (f b Y) in M using I :=
  ⟪∀ x, x ∈ Y ↔ Fe_prefix_image_d(f, b, x)⟫

/-- 编号有限二叉列，每条分支取其全部前缀的编号。不同分支只有有限个公共编号。 -/
theoremₛ fe_binary_ad_l (h : M.Models ZF) {ω P X ν} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (xi : Sp_inf_d I ω X) (size : M.CardinalLessOrEqual I ν P) :
    ∃ g, M.IsSetFunctionFromTo I g ν P ∧
      (∀ a A, M.PairMember I a A g → Sp_inf_d I ω A ∧ M.MemberSubset A X) ∧
      ∀ a b A B, M.PairMember I a A g → M.PairMember I b B g → a ≠ b → Fe_orth_d I ω A B := by
  let K := ZF.modelsKP h
  let wo := hw.isOrdinal K
  obtain ⟨z, empty, zw⟩ := hw.1.1
  obtain ⟨o, oz, ow⟩ := hw.1.2 z zw
  have zo : z ≠ o := fun eq => empty z (eq.symm ▸ oz.predecessor_mem)
  obtainₛ D, dd := ⟪{z, o}⟫
  obtain ⟨S, ss, sw⟩ := ZF.fseq_countable_space_l I h hw
    (ZF.exists_inclusionInjection h I (fun x xd => ((dd x).mp xd).elim (fun eq => eq.symm ▸ zw) (fun eq => eq.symm ▸ ow)))
  obtain ⟨e, ei⟩ := sw
  obtain ⟨j, jj⟩ := sp_infinite_omega_l I h hw xi.1 xi.2
  obtain ⟨f, ff⟩ := ZF.exists_compositionInjection h I ei jj.1
  obtainₛ G, gg := ⟪ω ⟶ D⟫ using I
  have trace b : ∃ Y, Fe_branch_codes_d I f b Y := by
    obtainₛ Y, yy := ⟪x ∈ X | Fe_prefix_image_d(f, b, x)⟫ using I
    exact ⟨Y, fun x => (yy x).trans ⟨fun xy => xy.2, fun ⟨s, sb, sx⟩ =>
      ⟨ff.1.output_mem_of_pairMember sx, ⟨s, sb, sx⟩⟩⟩⟩
  obtainₛ F, fn, fr := ⟪b ∈ G ↦ Y ∈ P | Fe_branch_codes_d(f, b, Y)⟫ using I
  case unique =>
    exact fun b _ Y V y v => h.1.eq_of_same_members Y V (fun x =>
      (y x).trans (v x).symm)
  case bound =>
    exact fun b Y _ y => (hP Y).mpr (fun x xy => by
      obtain ⟨_, _, sx⟩ := (y x).mp xy
      balance [xi.1, ff.1.output_mem_of_pairMember])
  have labels {b Y} (bf : M.IsSetFunctionFromTo I b ω D) (yy : Fe_branch_codes_d I f b Y) :
      ∃ l, M.IsSetInjectionFromTo I l ω Y ∧
        ∀ n x, M.PairMember I n x l ↔ M.mem n ω ∧ Fe_prefix_code_d I D f b n x := by
    obtainₛ l, lf, edge := ⟪n ∈ ω ↦ x ∈ Y | Fe_prefix_code_d(D, f, b, n, x)⟫ using I
    case total =>
      intro n nw
      obtain ⟨s, sf, sb, _⟩ := ds_prefix_l I h hw bf nw
      obtain ⟨x, _, sx⟩ := ff.1.2.2 s ((ss s).mpr ⟨n, nw, sf⟩)
      exact ⟨x, ⟨s, sf, sb, sx⟩⟩
    case unique =>
      intro n _ x y nx ny
      obtain ⟨s, _, sb, sx⟩ := nx
      obtain ⟨t, _, tb, ty⟩ := ny
      have eq := sb.eq h.1 tb
      subst t
      balance [ff.1.1.2]
    case bound =>
      intro n x _ nx
      obtain ⟨s, sf, sb, sx⟩ := nx
      exact (yy x).mpr ⟨s, (ds_restrict_iff_l I sf bf.1).mp sb, sx⟩
    refine ⟨l, ⟨lf, ?_⟩, edge⟩
    intro n m x nx mx
    obtain ⟨s, sf, _, sx⟩ := ((edge n x).mp nx).2
    obtain ⟨t, tf, _, tx⟩ := ((edge m x).mp mx).2
    have eq := ff.2 s t x sx tx
    subst t
    exact sf.2.1.eq h.1 tf.2.1
  have inf {b Y} (bg : M.mem b G) (yy : Fe_branch_codes_d I f b Y) : Sp_inf_d I ω Y := by
    obtain ⟨l, lf, _⟩ := labels ((gg b).mp bg) yy
    exact ⟨fun x xy => ((yy x).mp xy).elim fun _ hx => xi.1 x (ff.1.output_mem_of_pairMember hx.2),
      fun ⟨n, nw, s, sf⟩ => ZF.omega_not_le_finite_l I h hw n nw (ZF.exists_compositionInjection h I lf sf)⟩
  have orth {b c Y V} (bg : M.mem b G) (cg : M.mem c G) (ne : b ≠ c)
      (yy : Fe_branch_codes_d I f b Y) (vv : Fe_branch_codes_d I f c V) : Fe_orth_d I ω Y V := by
    have bf := (gg b).mp bg
    have cf := (gg c).mp cg
    obtain ⟨n, u, v, nw, nu, nv, ne'⟩ := ds_differ_l I h.1 bf cf ne
    obtain ⟨m, mn, mw⟩ := hw.1.2 n nw
    obtain ⟨l, lf, read⟩ := labels bf yy
    obtainₛ r, rr := ⟪l ↾ m⟫ using I
    have rf := rr.isSetFunctionFromTo lf.1 (wo.transitive m mw)
    obtainₛ B, br := ⟪ranₛ(r)⟫
    have finite := ZF.finite_image_l I h hw ⟨m, mw, ZF.exists_inclusionInjection h I (fun _ => id)⟩
      (⟨rf.1, rf.2.1, fun k km => (rf.2.2 k km).imp fun x kx => ⟨(br x).mpr ⟨k, kx.2⟩, kx.2⟩⟩ :
        M.IsSetFunctionFromTo I r m B) (fun x xb => ((br x).mp xb).imp fun k kx => ⟨rf.input_mem_of_pairMember kx, kx⟩)
    refine ⟨B, finite, fun x xy xv => ?_⟩
    obtain ⟨s, sb, sx⟩ := (yy x).mp xy
    obtain ⟨t, tc, tx⟩ := (vv x).mp xv
    have eq := ff.2 s t x sx tx
    subst t
    obtain ⟨k, kw, sf⟩ := (ss s).mp (ff.1.input_mem_of_pairMember sx)
    have bs := (ds_restrict_iff_l I sf bf.1).mpr sb
    have cs := (ds_restrict_iff_l I sf cf.1).mpr tc
    have km : M.mem k m := by
      rcases wo.compare_eq_l h.1 kw nw with eq | kn | nk
      · exact eq.symm ▸ mn.predecessor_mem
      · exact (mn k).mpr (Or.inl kn)
      · exact (ne' (sf.1.2 n u v ((bs.2 n u).mpr ⟨nk, nu⟩) ((cs.2 n v).mpr ⟨nk, nv⟩))).elim
    exact (br x).mpr ⟨k, (rr.2 k x).mpr ⟨km, (read k x).mpr ⟨kw, s, sf, bs, sx⟩⟩⟩
  obtain ⟨a, aa⟩ := ZF.equinumerous_powerSet_functionSpace h I hP dd zo gg
  obtain ⟨e, ei⟩ := size
  obtain ⟨J, ji⟩ := ZF.exists_compositionInjection h I ei aa.1
  obtainₛ g, gf, gr := ⟪F ∘ J⟫ via ji.1, fn
  refine ⟨g, gf, fun k Y ky => ?_, fun k l Y V ky lv ne => ?_⟩
  · obtain ⟨_, b, _, by'⟩ := (gr k Y).mp ky
    have yy := ((fr b Y).mp by').2
    exact ⟨inf (fn.input_mem_of_pairMember by') yy, fun x xy => ((yy x).mp xy).elim fun _ hx =>
      ff.1.output_mem_of_pairMember hx.2⟩
  · obtain ⟨_, b, kb, by'⟩ := (gr k Y).mp ky
    obtain ⟨_, c, lc, cv⟩ := (gr l V).mp lv
    exact orth (fn.input_mem_of_pairMember by') (fn.input_mem_of_pairMember cv)
      (fun eq => ne (ji.2 k l b kb (eq.symm ▸ lc)))
      (((fr b Y).mp by').2) (((fr c V).mp cv).2)

end YesMetaZFC.SetTheory.Combinatorics
