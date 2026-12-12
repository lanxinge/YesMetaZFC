import YesMetaZFC.SetTheory.Topology.NovakRefinement

/-! # 细化矩阵中种子的分叉与延续 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 与反链成员相容的条件若模有限包含于另一成员，两成员必相同。 -/
theorem nv_hit_unique_l (h : M.Models ZF) {ω A B C Y} (hw : M.IsOmega ω)
    (ad : Fe_ad_d I ω A) (ba : M.mem B A) (ca : M.mem C A)
    (yb : Fe_subset_d I ω Y B) (yc : ¬ Fe_orth_d I ω Y C) : B = C :=
  Classical.byContradiction fun ne => yc (fe_orth_almost_left_l I h hw yb (ad.2 B ba C ca ne))

/-- 相容就是存在共同的无限子集。 -/
theorem nv_hit_inter_l (h : M.Models ZF) {ω X B}
    (xi : Sp_inf_d I ω X) (xb : ¬ Fe_orth_d I ω X B) :
    ∃ Y, Sp_inf_d I ω Y ∧ M.MemberSubset Y X ∧ M.MemberSubset Y B := by
  obtain ⟨Y, yy⟩ := KP.intersection_exists_d (ZF.modelsKP h) X B
  have yx : M.MemberSubset Y X := fun x hx => ((yy x).mp hx).1
  exact ⟨Y, ⟨fun x hx => xi.1 x (yx x hx), fun yf => xb ((fe_orth_iff_inter_l I h yy).mpr yf)⟩,
    yx, fun x hx => ((yy x).mp hx).2⟩

/-- 子集已经相容时，原集合也相容。 -/
theorem nv_hit_mono_l {ω X Y B} (yx : M.MemberSubset Y X)
    (yb : ¬ Fe_orth_d I ω Y B) : ¬ Fe_orth_d I ω X B :=
  fun ⟨F, ff, xb⟩ => yb ⟨F, ff, fun x xy => xb x (yx x xy)⟩

theorem nv_almost_hit_l (h : M.Models ZF) {ω Y B} (hw : M.IsOmega ω)
    (yi : Sp_inf_d I ω Y) (yb : Fe_subset_d I ω Y B) : ¬ Fe_orth_d I ω Y B := by
  obtain ⟨F, ff, yb⟩ := yb
  rintro ⟨G, gg, orth⟩
  obtain ⟨H, hh⟩ := KP.exists_unionOfTwo (ZF.modelsKP h) F G
  exact yi.2 (ZF.finite_subset_l I h (ZF.finite_union_l I h hw ff gg hh)
    (fun x xy => (hh x).mpr ((yb x xy).elim (fun xb => Or.inr (orth x xy xb)) Or.inl)))

/-- 在任一更晚层仍可选到与种子相容的后继。 -/
theorem nv_hit_refine_l (h : M.Models ZF) {ω κ T X i j A L B}
    (hw : M.IsOmega ω) (m : Nv_refining_matrix_d I ω κ T) (xi : Sp_inf_d I ω X)
    (ij : M.mem i j) (ia : M.PairMember I i A T) (jl : M.PairMember I j L T)
    (ba : M.mem B A) (xb : ¬ Fe_orth_d I ω X B) :
    ∃ C, M.mem C L ∧ Fe_subset_d I ω C B ∧ ¬ Fe_orth_d I ω X C := by
  obtain ⟨Y, yi, yx, yb⟩ := nv_hit_inter_l I h xi xb
  obtain ⟨C, cl, yc⟩ := (m.level j L jl).2 Y yi
  obtain ⟨D, da, cd⟩ := m.refines i j A L ij ia jl C cl
  have cb : ¬ Fe_orth_d I ω C B := fun cb => nv_hit_mono_l I yb yc (fe_orth_symm_l I cb)
  have eq := nv_hit_unique_l I h hw (m.level i A ia).1 da ba cd cb
  exact ⟨C, cl, eq ▸ cd, nv_hit_mono_l I yx yc⟩

/-- 对种子与节点的交集使用分裂测试，得到严格更晚一层的两个后继。 -/
theorem nv_seed_split_l (h : M.Models ZF) {ω κ T X i A B}
    (hw : M.IsOmega ω) (m : Nv_refining_matrix_d I ω κ T) (xi : Sp_inf_d I ω X)
    (ia : M.PairMember I i A T) (ba : M.mem B A) (xb : ¬ Fe_orth_d I ω X B) :
    ∃ j L C D, M.mem i j ∧ M.PairMember I j L T ∧ M.mem C L ∧ M.mem D L ∧ C ≠ D ∧
      Fe_subset_d I ω C B ∧ Fe_subset_d I ω D B ∧
        ¬ Fe_orth_d I ω X C ∧ ¬ Fe_orth_d I ω X D := by
  let ko := m.sequence.1
  have ik := (m.sequence.2.2 i).mpr ⟨A, ia⟩
  obtain ⟨Y, yi, yx, yb⟩ := nv_hit_inter_l I h xi xb
  obtain ⟨j, L, C, D, jl, cl, dl, ne, yc, yd⟩ := m.shatters Y yi
  have bc C (yc : ¬ Fe_orth_d I ω Y C) : ¬ Fe_orth_d I ω B C := nv_hit_mono_l I yb yc
  have jk := (m.sequence.2.2 j).mpr ⟨L, jl⟩
  have ij : M.mem i j := by
    rcases ko.compare_eq_l h.1 ik jk with eq | ij | ji
    · subst j
      have eq := m.sequence.2.1.2 i A L ia jl
      subst L
      obtain ⟨O, emp⟩ := KP.exists_empty (ZF.modelsKP h)
      have bb : Fe_subset_d I ω B B := ⟨O, ZF.finite_empty_l I h hw emp, fun _ b => Or.inl b⟩
      exact (ne ((nv_hit_unique_l I h hw (m.level i A ia).1 ba cl bb (bc C yc)).symm.trans
        (nv_hit_unique_l I h hw (m.level i A ia).1 ba dl bb (bc D yd)))).elim
    · exact ij
    · obtain ⟨E, el, be⟩ := m.refines j i L A ji jl ia B ba
      exact (ne ((nv_hit_unique_l I h hw (m.level j L jl).1 el cl be (bc C yc)).symm.trans
        (nv_hit_unique_l I h hw (m.level j L jl).1 el dl be (bc D yd)))).elim
  have below C (cl : M.mem C L) (yc : ¬ Fe_orth_d I ω Y C) : Fe_subset_d I ω C B := by
    obtain ⟨E, ea, ce⟩ := m.refines i j A L ij ia jl C cl
    have cb := fun orth => bc C yc (fe_orth_symm_l I orth)
    exact nv_hit_unique_l I h hw (m.level i A ia).1 ea ba ce cb ▸ ce
  exact ⟨j, L, C, D, ij, jl, cl, dl, ne, below C cl yc, below D dl yd, nv_hit_mono_l I yx yc, nv_hit_mono_l I yx yd⟩

end YesMetaZFC.SetTheory.Topology
