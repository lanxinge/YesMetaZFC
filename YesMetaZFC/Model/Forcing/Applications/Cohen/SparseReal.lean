import YesMetaZFC.Model.Forcing.Applications.Cohen.SparseFlip

/-! # 把稀疏修改后的实际泛滤读成商模型中的新实数 -/
namespace YesMetaZFC.Model.Forcing.Internal.SparseCohen
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Multiverse.SparseTrace
universe u

variable {M : Structure.{u}} {ω Y B R o l : M.Domain} {U : M.Domain → Prop}
  {Z : M.Models ZF} (c : Coin M Z ω Y B R o l)

theoremₛ coin_exists_l (Z : M.Models ZF) (hw : M.IsOmega ω) :
    ∃ Y B R o l, Coin M Z ω Y B R o l ∧ M.mem o B := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨o,empty,_⟩ := hw.1.1
  letₛ Y := ⟪{o,(succₛ(o) as l)}⟫
  obtain ⟨B,cond⟩ := ZF.fn_set_l I Z ω ω Y
  obtain ⟨R,le,order,_⟩ := subset_order_l M Z B
  have diff : o ≠ l := by
    intro eq
    have p := hl.predecessor_mem
    rw [← eq] at p
    exact empty _ p
  exact ⟨Y,B,R,o,l,⟨hw,hY,diff,cond,le,order⟩,(cond _).mpr (ZF.fn_empty_l I Z hw empty)⟩

namespace Coin
include c

/-- 在给定旧集合的下一处未决位强制让答案不同。 -/
theoremₛ new_l (G : Generic_d M B R B U) : ¬ Coded_l M ω (Bit_l M l U) := by
  rintro ⟨X,h⟩
  obtain ⟨b,u⟩ := G.inhabited
  letₛ D := ⟪p ∈ B | ∃ i ∈ ω, (i ∈ X ∧ entry_sat_l(i,o,p)) ∨
     (i ∉ X ∧ entry_sat_l(i,l,p))⟫
  obtain ⟨p,hp,m⟩ := G.meets b u D (by
    intro q above
    obtain ⟨j,jw,fresh⟩ := c.support_l above.1
    have insert y (hy : M.mem y Y) :
        ∃ t, Below_d M B R B t q ∧ Entry_d M j y t := by
      obtain ⟨t,ft,inc,val⟩ := ZF.fn_insert_l (kp_pair_l (ZF.modelsKP Z)) Z c.nat
        ((c.cond q).mp above.1) jw hy
        (fun ⟨v,p⟩ => KP.mem_irrefl_d (ZF.modelsKP Z) _ (fresh _ v p))
      exact ⟨t,subset_below_l Z c.le above.1 ((c.cond _).mpr ft) inc,val⟩
    by_cases x : M.mem j X
    · obtain ⟨t,g,k⟩ := insert o ((c.colors _).mpr (Or.inl rfl))
      exact ⟨t,g,(hD t).mpr ⟨g.1,j,jw,Or.inl ⟨x,k⟩⟩⟩
    · obtain ⟨t,g,k⟩ := insert l ((c.colors _).mpr (Or.inr rfl))
      exact ⟨t,g,(hD t).mpr ⟨g.1,j,jw,Or.inr ⟨x,k⟩⟩⟩)
  obtain ⟨_,i,w,data⟩ := (hD p).mp m
  rcases data with ⟨a,v⟩ | ⟨n,v⟩
  · obtain ⟨q,hq,e⟩ := (h i w).mp a
    obtain ⟨t,ht,d,f⟩ := G.directed _ _ hp hq
    obtain ⟨p₁,r₁,m₁⟩ := v
    obtain ⟨p₂,r₂,m₂⟩ := e
    exact c.diff (((c.cond _).mp (G.proper _ ht).1).1.1.2 i o l
      ⟨p₁,r₁,((c.le _ _).mp d).2.2 _ m₁⟩ ⟨p₂,r₂,((c.le _ _).mp f).2.2 _ m₂⟩)
  · exact n ((h i w).mpr ⟨p,hp,v⟩)

local_alias "E" => extension_l M Z B R B U

/-- 先固定一份地面名字。每个包含基条件的泛滤都得到完整的逐位方程。 -/
theoremₛ name_l {b} (bb : M.mem b B) :
    ∃ t, Name_d M B t ∧ ∀ {U}, Generic_d M B R B U → U b →
      ∀ (e : M.Domain → Name_quot_l M B R B U),
      (∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) →
      ∀ r, Qval_d M B R B U t r → ∀ x, x ∈ r ↔
        ∃ i, M.mem i ω ∧ Bit_l M l U i ∧ e i = x := by
  let ρ : Env M 3 := ⟨fun i => [b,ω,l].get i,fun _ => b⟩
  let φ : BinarySchema 3 := {code := closedₛ set! (p s b w l)
    ⟪∃ i, i ∈ w ∧ ⌜check_m⌝ₚ(b,i,s) ∧ ⌜entry_m⌝ₚ(i,l,p)⟫}
  have read s p : φ.denote ρ s p ↔ ∃ i, M.mem i ω ∧ Check_d M b i s ∧ Entry_d M i l p := by
    simp only [schema_eval,φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,check_sat_l M Z.1,entry_sat_l M Z.1]
    rfl
  obtain ⟨S,Sdef,Sn⟩ := check_image_l Z bb ω
  obtain ⟨t,nt,_,val⟩ := name_comp_l M Z φ ρ B S Sn
  refine ⟨t,nt,?_⟩
  intro V G _ e ck r hr x
  rw [qval_mem_l c.order Z G hr]
  constructor
  · rintro ⟨s,p,pair,u,si⟩
    obtain ⟨j,jw,js,v⟩ := (read _ _).mp ((val _ _).mp pair).2.2
    exact ⟨j,jw,⟨p,u,v⟩,qval_unique_l (ck _ _ js) si⟩
  · rintro ⟨i,iw,⟨p,u,v⟩,rfl⟩
    obtain ⟨s,cs,_⟩ := zf_check_l M Z bb i
    exact ⟨s,p,(val _ _).mpr ⟨(Sdef _).mpr ⟨i,iw,cs⟩,(G.proper _ u).1,
      (read _ _).mpr ⟨i,iw,cs,v⟩⟩,u,ck _ _ cs⟩

/-- 按 `check(i)` 与决定 i 为真的条件制作实数名，在同一泛型商中求值。 -/
theoremₛ read_l (G : Generic_d M B R B U) {b} (hb : U b)
    (e : M.Domain → (E).Domain)
    (ck : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) (ei : Function.Injective e) :
    Realized_l (N := E) ω e (Bit_l M l U) := by
  have bb := (G.proper _ hb).1
  obtain ⟨t,nt,val⟩ := c.name_l bb
  obtain ⟨r,hr⟩ := name_value_l (R := R) (z := B) (U := U) nt
  refine ⟨r,fun i iw => (val G hb e ck r hr (e i)).trans ?_⟩
  exact ⟨fun ⟨_,_,h,eq⟩ => ei eq ▸ h,fun h => ⟨i,iw,h,rfl⟩⟩

/-- 每一份内部有界的读数都在原地模型中。 -/
theoremₛ local_bits_l (G : Generic_d M B R B U) : Local_l M ω (Bit_l M l U) := by
  obtain ⟨p,g⟩ := G.inhabited
  obtain ⟨e,ck,full,ei⟩ := check_map_l c.order Z G g
  obtain ⟨r,read⟩ := c.read_l G g e ck ei
  have ext := preserves_zf_l c.order Z G
  have ow := image_omega_kp_l e ei full Z (ZF.modelsKP ext) c.nat
  intro b bw
  let eb := e b
  letₛ D := ⟪i ∈ eb | i ∈ r⟫ via ext
  obtain ⟨A,_,eq⟩ := image_finite_subset_pull_l Z ext e ei full c.nat ow bw
    (B := D) (fun i h => ((hD _).mp h).1)
  refine ⟨A,fun i ib => ?_⟩
  have iw := c.nat.transitive (ZF.modelsKP Z) _ bw _ ib
  exact (image_member_l e ei full).symm.trans (eq.symm ▸ ((hD (e i)).trans
    ((and_iff_right ((image_member_l e ei full).mpr ib)).trans (read i iw))))

end Coin
end YesMetaZFC.Model.Forcing.Internal.SparseCohen
