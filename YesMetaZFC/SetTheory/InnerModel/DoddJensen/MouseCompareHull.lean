import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCritical

/-! # 鼠模型的生成壳在实际迭代中的像

迭代逐点固定生成界，有限序数参数按箭头取像。由这些种子在目标层内取壳，
其整个载体就是箭头的值域，逆箭头给出原鼠模型载体的传递坍塌。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_history_d.generator_range_l (Z : M.Models ZF)
    {ω D X U α L Q G K V i j a Y W c R b N S d P f ρ p : M.Domain}
    (hw : M.IsOmega ω) (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a Y W c R) (sj : Dj_at_d Q K V j b N S d P)
    (gen : Dj_gen1_d (ZF.modelsKP Z) ω a Y W ρ p) :
    let k := ZF.modelsKP Z
    ∃ q A β J T H F, Rd_entry_d ρ ρ f ∧ Rd_entry_d p q f ∧
      Finite_d (kp_pair_l k) ω q ∧ (∀ x, M.mem x q → M.IsOrdinal x) ∧
      Ra_cut_d S N A ∧ M.IsOrdinal β ∧ Ra_order_value_d A β N J ∧
      (∀ x, M.mem x T ↔ M.mem x ρ ∨ x = q) ∧ Ra_sw_hull_d k ω A N J T H ∧
      (∀ y, M.mem y H ↔ ∃ x, Rd_entry_d x y f) ∧ Mc_iso_d H Y F ∧
      (∀ x y, Rd_entry_d y x F ↔ Rd_entry_d x y f) := by
  let k := ZF.modelsKP Z
  let Kp := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have pY := gen.parameter_mem_l
  obtain_dep ⟨rh,fin,ord,B,γ,J₀,T₀,cut,oγ,hJ₀,hT₀,hull⟩ := gen
  obtain_dep ⟨st,B',src⟩ := h.stages i a Y W c R si
  obtain_dep ⟨en,A,dst⟩ := h.stages j b N S d P sj
  have eq := ra_cut_unique_l Z.1 src.1 cut
  subst B'
  obtain_dep ⟨s,os,hs⟩ := st.level
  obtain_dep ⟨t,ot,ht⟩ := en.level
  have hY := ja_value_trace_l Kp os hs cut
  have hN := ja_value_trace_l Kp ot ht dst.1
  have f₁ := (h.elementary_l Z).arrows i j f c Y B R d N A P ij si.2.2.1 sj.2.2.1 src.2 dst.2
  have f₀ := f₁.s0_l I
  obtain_dep ⟨q,_,pq⟩ := f₁.inject.1.2.2 p pY
  obtain_dep ⟨β,J,oβ,hJ⟩ := ja_order_rep_l Z ot hN
  obtain_dep ⟨T,hT⟩ := KP.exists_insert k ρ q
  have fix x (hx : M.mem x ρ) := h.fixed_l Z ij si.1 (st.ordinal.transitive ρ rh x hx)
  have seeds y : M.mem y T ↔ ∃ x, M.mem x T₀ ∧ Rd_entry_d x y f := by
    refine (hT y).trans ⟨?_,?_⟩
    · rintro (low | rfl)
      · exact ⟨y,(hT₀ y).mpr (.inl low),fix y low⟩
      · exact ⟨p,(hT₀ p).mpr (.inr rfl),pq⟩
    · rintro ⟨x,xT,xy⟩
      rcases (hT₀ x).mp xT with low | eq
      · exact .inl (f₁.inject.1.1.2 x x y (fix x low) xy ▸ low)
      · subst x
        exact .inr (f₁.inject.1.1.2 p q y pq xy).symm
  obtain_dep ⟨H,hH,image⟩ := hull.image_l Z hw os hY ot hN oγ hJ₀ oβ hJ src.2 dst.2 f₁ seeds
  have ran y : M.mem y H ↔ ∃ x, Rd_entry_d x y f :=
    (image y).trans (exists_congr fun _ => ⟨And.right,fun a => ⟨f₁.inject.1.input_mem_of_pairMember a,a⟩⟩)
  obtain_dep ⟨C,F,hC,iso,inv⟩ := f₀.range_collapse_l Z src.2 dst.2
  have eq : C = H := Z.1.eq_of_same_members C H (fun y => (hC y).trans (ran y).symm)
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l Kp
  have nt : M.MemberSubset ω Y := fun n hn => ja_natural_mem_l Z hY pY ((nat n).mp (hw.eq_l Z.1 hw' ▸ hn))
  have tx := ja_value_trans_l Kp hY
  have ty := ja_value_trans_l Kp hN
  obtain ⟨finite,mem⟩ := f₀.finite_image_l Z hw src.2 dst.2 tx ty (ja_value_closed_l Kp os hY).1 nt pq fin
  have ord' y (hy : M.mem y q) : M.IsOrdinal y := by
    obtain_dep ⟨x,hx,xy⟩ := (mem y).mp hy
    exact (f₀.ordinal_l k src.2 dst.2 tx ty xy).mp (ord x hx)
  exact ⟨q,A,β,J,T,H,F,h.fixed_l Z ij si.1 rh,pq,finite,ord',dst.1,oβ,hJ,hT,hH,ran,eq ▸ iso,inv⟩

end YesMetaZFC.SetTheory.InnerModel
