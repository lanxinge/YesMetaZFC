import YesMetaZFC.SetTheory.Stationary.CountableCaptureHull

/-! # 坏壳与低塔条件相容时的实际初始壳

先把全塔共同加强投影成可数点条件，再取同时包含固定参数的可数初等壳。
两份交迹精确回读为原条件中的点，提供后续目标捕获壳的实际输入。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ch_hit_of_trace_l {a U X t : M.Domain} (union : M.IsUnionOf U a)
    (trace : Sp_inter_d U X t) : Ch_hit_d a X t :=
  ⟨fun x hx => ((trace x).mp hx).1,
    fun x hx => (union x).mp ((trace x).mp hx).2,
    fun z hz x hx hX => (trace x).mpr ⟨hX,(union x).mpr ⟨z,hz,hx⟩⟩⟩

/-- 真正相容的两条件同时成为初始可数壳的捕获点；固定参数也实际入壳。 -/
theorem ch_compatible_initial_l (hZFC : M.Models ZFC) {ω δ V W a b t H c R B : M.Domain}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (ha : Ct_cond_d I ω V a) (hb : Ct_cond_d I ω V b)
    (ht : Ft_cond_d I ω W t) (ta : Ft_le_d (M := M) t a) (tb : Ft_le_d (M := M) t b)
    (model : Smdl_d I c H R) (hVH : M.MemberSubset V H)
    (hBH : M.MemberSubset B H) (smallB : M.CardinalLessOrEqual I B ω)
    (haB : M.mem a B) (hbB : M.mem b B) : ∃ X d S x y,
      Ssub_d I c d H R X S ∧ Selem_d I ω c d ∧ M.MemberSubset B X ∧ M.CardinalLessOrEqual I X ω ∧
      M.mem a X ∧ M.mem b X ∧ M.mem x a ∧ Ch_hit_d a X x ∧ M.mem y b ∧ Ch_hit_d b X y := by
  have Z := ZFC.models_zf_l hZFC
  obtain ⟨p,hp,_,pa,pb⟩ := ct_common_refine_l I Z hω limit rank ha hb ht ta tb
  obtain ⟨_,U,K,union,stationary⟩ := hp.1
  have hU := ft_support_rank_l I Z rank hp.1.1 union
  have UH : M.MemberSubset U H := fun x hx => hVH x ((v_transitive_l I rank) U hU x hx)
  obtain ⟨X,d,S,sx,ex,bx,count,z,hz,trace⟩ := ch_stationary_initial_l I hZFC hω model hBH smallB UH ⟨stationary,hp.2⟩
  obtain ⟨_,A,_,ua,_⟩ := ha.1
  obtain ⟨_,D,_,ub,_⟩ := hb.1
  have readA := ft_le_read_l Z.1 union ua pa
  have readB := ft_le_read_l Z.1 union ub pb
  obtain ⟨x,hx,capA⟩ := readA.2 z hz
  obtain ⟨y,hy,capB⟩ := readB.2 z hz
  exact ⟨X,d,S,x,y,sx,ex,bx,count,bx a haB,bx b hbB,hx,
    ch_hit_of_trace_l ua (trace.comp_l readA.1 capA),hy,
    ch_hit_of_trace_l ub (trace.comp_l readB.1 capB)⟩

end YesMetaZFC.SetTheory.Stationary
