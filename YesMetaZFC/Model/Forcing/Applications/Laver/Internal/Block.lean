import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Greedy

/-! # 一个树干上的决定障碍 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

namespace SplitCase
variable {I : kpair_convention_l.Interpretation M} {ω J F B 𝒟 C p : M.Domain}
variable (H : SplitCase I ω J F B 𝒟 C p)
include H

/-- 冲突的两个子树即使不相容，也不能同时在一个已决定的条件下保留分支。 -/
private theorem conflict_l {T P Q V W a}
    (t : M.mem T B) (l : T ⊑ p) (dec : Lc_dec_d M C T a)
    (b : M.mem P B) (c : M.mem Q B)
    (v : M.mem V B) (vt : V ⊑ T) (vp : V ⊑ P)
    (w : M.mem W B) (wt : W ⊑ T) (wq : W ⊑ Q)
    (d : Lc_diff_d M C P Q a) : False := by
  obtain ⟨i, m, x, y, g, h, e⟩ := d
  obtain ⟨z, f⟩ := dec i m
  exact e ((H.unique v (sub_trans_l vt l) (H.lower b v vp g) (H.lower t v vt f)).trans
    (H.unique w (sub_trans_l wt l) (H.lower c w wq h) (H.lower t w wt f)).symm)

/-- 内部纯加强上的核心障碍。a 是同一个内部测试集，对所有同干加强都有效。 -/
theoremₛ block_l {T s} (b : M.mem T B) (l : T ⊑ p) (r : Lt_at_d M T s) :
    ∃ a, M.mem a 𝒟 ∧ ∃ Q, M.mem Q B ∧ Q ⊑ T ∧ Lt_at_d M Q s ∧ Lc_block_d M B C Q s a := by
  have z := H.zf
  obtain ⟨a, ma, G, fn, pick⟩ := H.greedy_l (s := s) b l
  letₛ D := ⟪k ∈ ω | ∃ t ∈ T, fseq_end_sat_l(ω, t, s, k)⟫ using I
  have wide : Wide_l M J D := by
    intro A h
    obtain ⟨k, w, n, u, m, c⟩ := H.split_l b r.1 h
    exact ⟨k, (hD k).mpr ⟨w, u, m, c⟩, n⟩
  letₛ E := ⟪G ↾ D⟫ using I
  have ef := hE.isSetFunctionFromTo fn (fun x m => ((hD x).mp m).1)
  obtain ⟨Q, q, v, u, back⟩ := H.paste_l b r.1 wide ef (by
    intro k R g
    obtain ⟨d, e⟩ := (hE.2 k R).mp g
    obtain ⟨_, t, m, c⟩ := (hD k).mp d
    obtain ⟨w, x, _⟩ := pick k R e t m c
    exact ⟨w, t, c, x⟩)
  refine ⟨a, ma, Q, q, v, u, ?_⟩
  intro S y x t dec
  have each {k w} (m : M.mem w S) (c : Fseq_end_d I ω w s k) :
      ∃ R, M.PairMember I k R G ∧ Lc_dec_d M C R a ∧ Lc_avoid_d I C a k G R ∧
        ∃ V, M.mem V B ∧ V ⊑ S ∧ V ⊑ R := by
    obtain ⟨R, e, _, d⟩ := back k w (x _ m) c
    have g := ((hE.2 k R).mp e).2
    obtain ⟨V, j, n, i⟩ := H.cut_l y m
    have vs : V ⊑ S := fun z h => ((i z).mp h).1
    have vr : V ⊑ R := fun z h => d z (x _ (vs z h)) ((i z).mp h).2
    rcases (pick k R g _ (v _ (x _ m)) c).2.2 with stop | ⟨det, h⟩
    · exact (stop V j vr n (H.dec_down_l y j vs dec)).elim
    · exact ⟨R, g, det, h, V, j, vs, vr⟩
  obtain ⟨A, _, d⟩ := H.ideal.1.2.1
  obtain ⟨k, hk, _, w, m, c⟩ := H.split_l y t.1 d
  obtain ⟨D', hD', single⟩ := H.free k hk
  obtain ⟨j, hj, ne, w', m', c'⟩ := H.split_l y t.1 hD'
  obtain ⟨R, g, e, h, V, zV, sV, rV⟩ := each m c
  obtain ⟨R', g', e', h', W, zW, sW, rW⟩ := each m' c'
  apply H.conflict_l y (sub_trans_l x (sub_trans_l v l)) dec
    (fn.output_mem_of_pairMember g) (fn.output_mem_of_pairMember g') zV sV rV zW sW rW
  rcases H.ord.compare_eq_l H.ext hj hk with eq | jk | kj
  · exact False.elim (ne ((single j).mpr eq))
  · exact h j jk R' g' e'
  · exact diff_symm_l (h' k kj R g e)

end SplitCase

end YesMetaZFC.Model.Forcing.Internal.Laver
