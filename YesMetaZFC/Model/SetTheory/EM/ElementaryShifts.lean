import YesMetaZFC.Model.SetTheory.EM.ElementaryTruth
import YesMetaZFC.SetTheory.MembershipInduction
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 由单点移动得到全元数不可分辨性

从右往左处理两个递增元组的差异。改变的坐标取两值中的较大者，
两个元组已相同的尾段与当前元组的首段都保持不动。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω c X R B u H n m a p s t : M.Domain}

/-- 两点间的初等映射固定基集、默认点与区间外的所有指定点。 -/
def Mc_shift_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω c X B u H : M.Domain) : Prop :=
  ∀ x y, M.mem x H → M.mem y H → M.mem x y → ∃ g, Smap_d I ω c c X X g ∧
    M.PairMember I x y g ∧ M.PairMember I u u g ∧ (∀ z, M.mem z B → M.PairMember I z z g) ∧
    ∀ z, M.mem z H → (M.mem z x ∨ M.mem y z) → M.PairMember I z z g

private set_predicate Mc_after_d / mc_after_m (n k s t) in M :=
  ⟪∀ i ∈ n, i ∉ k → ∀ x y, rd_entry0_sat_l(i,x,s) → rd_entry0_sat_l(i,y,t) →
    Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
namespace Mc_shift_d
variable (hw : M.IsOmega ω) (model : Smem_d I c X R) (hx : M.MemberSubset H X)
  (ord : ∀ x, M.mem x H → M.IsOrdinal x) (h : Mc_shift_d I ω c X B u H)
include hw model hx ord h

private theoremₛ move_l {b i x y} (step : M.SuccessorOf b i) (in' : M.mem i n)
    (fs : Fn0_d n H s) (ft : Fn0_d n H t) (is' : M.IsIncreasingOrdinalSequence I s n)
    (it : M.IsIncreasingOrdinalSequence I t n) (same : Mc_after_d n b s t)
    (ix : Rd_entry_d i x s) (iy : Rd_entry_d i y t) (xy : M.mem x y) :
    ∃ g v, Smap_d I ω c c X X g ∧ Rd_entry_d u u g ∧ (∀ z, M.mem z B → Rd_entry_d z z g) ∧
      Fn0_d n H v ∧ M.IsIncreasingOrdinalSequence I v n ∧ Smap_assign_d I n g s v ∧ Mc_after_d n i v t := by
  obtain_dep ⟨g, map, move, uu, fix, out⟩ := h x y (fs.bound_l ix).2 (ft.bound_l iy).2 xy
  obtainₛ v, fv, comp := ⟪g ∘ s⟫ via (fn0_function_l k (fs.mono_target_l hx)), map.1.1
  have on' := is'.1.1.1
  have keep j z (jz : Rd_entry_d j z s) (ne : j ≠ i) : Rd_entry_d z z g := by
    have jn := (fs.bound_l jz).1
    apply out z (fs.bound_l jz).2
    rcases on'.compare_eq_l Z.1 jn in' with eq | ji | ij
    · exact (ne eq).elim
    · exact .inl (is'.2 j jn i in' ji z x jz ix)
    have jb : ¬ M.mem j b := by
      intro hj
      rcases (step j).mp hj with lt | eq
      · exact KP.mem_irrefl_d k j ((on'.mem jn).transitive i ij j lt)
      · exact KP.mem_irrefl_d k i ((eq i).mp ij)
    obtain_dep ⟨w, _, jw⟩ := ft.2.1 j jn
    exact .inr ((same j jn jb z w jz jw).symm ▸ it.2 i in' j jn ij y w iy jw)
  have range j z (jz : Rd_entry_d j z v) :
      (j = i ∧ z = y) ∨ (j ≠ i ∧ Rd_entry_d j z s) := by
    obtain_dep ⟨_, w, jw, wz⟩ := (comp j z).mp jz
    by_cases eq : j = i
    · subst j
      obtain rfl := (fn0_function_l k fs).1.2 i w x jw ix
      exact .inl ⟨rfl, map.1.1.1.2 _ _ _ wz move⟩
    exact .inr ⟨eq, (map.1.1.1.2 _ _ _ wz (keep j w jw eq)).symm ▸ jw⟩
  have bound : Fn0_d n H v := (fn0_of_function_l k fv).retarget_l fun j z jz =>
    (range j z jz).elim (fun h => h.2.symm ▸ (ft.bound_l iy).2) (fun h => (fs.bound_l h.2).2)
  refine ⟨g, v, map, uu, fix, bound, ⟨⟨⟨on', fv.1, fv.2.1⟩,
    fun _ _ z jz => ord z (bound.bound_l jz).2⟩, ?_⟩,
    fun j jn w z jw wz => (comp j z).mpr ⟨jn, w, jw, wz⟩, ?_⟩
  · intro j jn l ln jl z w jz lw
    obtain_dep ⟨_, r, jr, rz⟩ := (comp j z).mp jz
    obtain_dep ⟨_, q, lq, qw⟩ := (comp l w).mp lw
    exact (map.member_l I Z hw model model rz qw).mp (is'.2 j jn l ln jl r q jr lq)
  · intro j jn ji z w jz jw
    rcases range j z jz with ⟨rfl, rfl⟩ | ⟨ne, hit⟩
    · exact (fn0_function_l k ft).1.2 _ _ _ iy jw
    exact same j jn (fun jb => ((step j).mp jb).elim ji (fun eq => ne (Z.1.eq_of_same_members j i eq))) z w hit jw

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M) in
private set_predicate Mc_prefix_d / mc_prefix_m (ω c X B u H n a p b) in M using J :=
  ⟪b ∈ ω → b ⊆ n → ∀ s t, Fn0_d(n,H,s) → Fn0_d(n,H,t) →
    Formula.satisfies_isIncreasingOrdinalSequence_iff(s,n) →
    Formula.satisfies_isIncreasingOrdinalSequence_iff(t,n) → Mc_after_d(n,b,s,t) →
    (Mc_truth_d(ω,c,X,B,u,n,a,p,s) ↔ Mc_truth_d(ω,c,X,B,u,n,a,p,t))⟫

/-- 归纳的变量是尚可不同的前缀长度，原公式与两个元组的总长都保持不变。 -/
theoremₛ indiscernible_l : Mc_indiscernible_d I ω c X B u H := by
  intro a l F r n m p s t ha hn hm hp fs ft si ti
  let φ : UnarySchema 9 := {
    code := closedₛ mc_prefix_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest }
  let ρ : Env M 9 := ⟨fun i => [ω,c,X,B,u,H,n,a,p].get i, fun _ => ω⟩
  have sat b : φ.denote ρ b ↔ Mc_prefix_d I ω c X B u H n a p b := readₛ mc_prefix_sat_l I Z.1 ..
  refine (sat n).mp (ZF.mem_ind_l M Z I φ ρ ?_ n) hn (fun _ v => v) s t fs ft si ti
    (fun _ ih nh => (nh ih).elim)
  intro b ih
  apply (sat b).mpr
  intro bw bn v w fv fw iv iw same
  rcases omega_cases_l k hw bw with empty | ⟨i, hi, step⟩
  · have eq := fv.ext_l Z.1 fw (by
      intro j jn
      obtain_dep ⟨x, _, jx⟩ := fv.2.1 j jn
      obtain_dep ⟨y, _, jy⟩ := fw.2.1 j jn
      exact ⟨x, jx, (same j jn (empty j) x y jx jy).symm ▸ jy⟩)
    exact eq ▸ Iff.rfl
  have inn := bn i step.predecessor_mem
  have prev := (sat i).mp (ih i step.predecessor_mem) hi (iv.1.1.1.transitive i inn)
  obtain_dep ⟨x, xh, ix⟩ := fv.2.1 i inn
  obtain_dep ⟨y, yh, iy⟩ := fw.2.1 i inn
  have raise' {v w x y} (fv : Fn0_d n H v) (fw : Fn0_d n H w)
      (iv : M.IsIncreasingOrdinalSequence I v n) (iw : M.IsIncreasingOrdinalSequence I w n)
      (same : Mc_after_d n b v w) (ix : Rd_entry_d i x v) (iy : Rd_entry_d i y w) (xy : M.mem x y) :
      Mc_truth_d I ω c X B u n a p v ↔ Mc_truth_d I ω c X B u n a p w := by
    obtain_dep ⟨g, q, map, uu, fix, fq, iq, comp, tail⟩ :=
      h.move_l Z hw model hx ord step inn fv fw iv iw same ix iy xy
    exact (map.mc_truth_l I Z hw fix uu hn hm (fn0_function_l k hp)
      (fn0_function_l k (fv.mono_target_l hx)) (fn0_function_l k (fq.mono_target_l hx)) comp ha).trans
        (prev q w fq fw iq iw tail)
  rcases KP.ordinal_trichotomy_l k (ord x xh) (ord y yh) with eq | lt | gt
  · apply prev v w fv fw iv iw
    intro j jn ji z q jz jq
    by_cases jb : M.mem j b
    · have ji' := Z.1.eq_of_same_members j i (((step j).mp jb).resolve_left ji)
      subst j
      exact ((fn0_function_l k fv).1.2 i z x jz ix).trans
        (eq.trans ((fn0_function_l k fw).1.2 i y q iy jq))
    exact same j jn jb z q jz jq
  · exact raise' fv fw iv iw same ix iy lt
  · exact (raise' fw fv iw iv (fun j jn jb z q jz jq => (same j jn jb q z jq jz).symm) iy ix gt).symm

end Mc_shift_d

end YesMetaZFC.SetTheory.Internal
