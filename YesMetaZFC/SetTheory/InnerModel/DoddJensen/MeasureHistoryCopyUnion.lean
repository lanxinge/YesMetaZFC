import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopyRecord

/-! # 极限长度的复制记录

替代收集全部严格较短的规范记录，函数图取并。任意有限组阶段可回到同一份
较短记录，所以相容性和每一阶段的递归方程从较短记录传到并集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theoremₛ dj_copy_record_union_l (Z : M.Models ZF)
    {D₀ X₀ V₀ D X V α L₀ Q₀ G₀ K₀ U₀ L Q G K U β init}
    (s : Dj_history_d (ZF.modelsKP Z) D₀ X₀ V₀ α L₀ Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U) (lim : M.IsLimitOrdinal β)
    (old : ∀ γ, M.mem γ β → ∃ J, Dj_copy_record_d (ZF.modelsKP Z) γ Q₀ G₀ K₀ U₀ Q G K U init J) :
    ∃ J, Dj_copy_record_d (ZF.modelsKP Z) β Q₀ G₀ K₀ U₀ Q G K U init J := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Record γ J := Dj_copy_record_d k γ Q₀ G₀ K₀ U₀ Q G K U init J
  let φ : BinarySchema 9 := {code := closedₛ set! (J β z u v w Q G K U e) ⟪
    ⌜dj_copy_record_m⌝ₚ(β, z, u, v, w, Q, G, K, U, e, J)⟫}
  have sat γ J : φ.denote envₛ[Q₀, G₀, K₀, U₀, Q, G, K, U, init] γ J ↔ Record γ J := by
    simp only [φ,schema_read,dj_copy_record_sat_l k]; rfl
  obtainₛ C, cC := ⟪γ ∈ β ↦ J | sat(γ, J)⟫
  case total => exact old
  case unique => exact fun γ hg J J' h h' => Dj_copy_record_d.unique_l Z s t (lim.1.mem hg) h h'
  letₛ J := ⟪⋃C⟫
  have record F : M.mem F C ↔ ∃ γ, M.mem γ β ∧ Record γ F :=
    cC F
  have spec {i f} : Rd_entry_d i f J ↔ ∃ γ F, M.mem γ β ∧ Record γ F ∧ Rd_entry_d i f F := by
    constructor
    · rintro ⟨p,ip,pJ⟩
      obtain_dep ⟨F,fC,pF⟩ := (hJ p).mp pJ
      balance via [record]
    · rintro ⟨γ,F,hg,hF,p,ip,pF⟩
      exact ⟨p,ip,(hJ p).mpr ⟨F,(record F).mpr ⟨γ,hg,hF⟩,pF⟩⟩
  have grow {γ δ F H i f} (hg : M.mem γ β) (gd : M.mem γ δ) (od : M.IsOrdinal δ)
      (hF : Record γ F) (hH : Record δ H) (if' : Rd_entry_d i f F) : Rd_entry_d i f H :=
    (((Dj_copy_record_d.compare_prefix_l Z s t (lim.1.mem hg) (od.transitive γ gd) hF hH).2 i f).mp if').2
  have fn : M.IsSetFunction I J := by
    constructor
    · intro p hp
      obtain_dep ⟨F,fC,pF⟩ := (hJ p).mp hp
      obtain_dep ⟨γ,_,r⟩ := (record F).mp fC
      balance [r.1.1.1]
    · intro i f g if' ig
      obtain_dep ⟨γ,F,hγ,r,if'⟩ := spec.mp if'
      obtain_dep ⟨δ,H,hδ,r',ig⟩ := spec.mp ig
      rcases lim.1.compare_eq_l Z.1 hγ hδ with rfl | gd | dg
      · have eq := Dj_copy_record_d.unique_l Z s t (lim.1.mem hγ) r r'
        balance [r.1.1.2]
      · balance [r'.1.1.2, grow, lim.1.mem]
      · balance [r.1.1.2, grow, lim.1.mem]
  have initial {γ F} (hg : M.mem γ β) (r : Record γ F) : Dj_restr_d J γ F := by
    refine ⟨r.1.1.1,fun i f => ⟨fun if' => ⟨(r.1.2.1 i).mpr ⟨f,if'⟩,spec.mpr ⟨γ,F,hg,r,if'⟩⟩,?_⟩⟩
    rintro ⟨hi,if'⟩
    obtain_dep ⟨g,ig⟩ := (r.1.2.1 i).mp hi
    exact fn.2 i g f (spec.mpr ⟨γ,F,hg,r,ig⟩) if' ▸ ig
  have around i (hi : M.mem i β) : ∃ γ F, M.mem γ β ∧ M.mem i γ ∧ Record γ F ∧ Dj_restr_d J γ F := by
    obtain_dep ⟨γ,hg,hiγ⟩ := lim.2.2 i hi
    obtainₛ F from old γ hg
    exact ⟨γ,F,hg,hiγ,hF,initial hg hF⟩
  have dom : M.IsDomainOf I β J := by
    intro i
    refine ⟨?_,?_⟩
    · intro hi
      obtain_dep ⟨γ,F,_,hiγ,r,p⟩ := around i hi
      balance [r.1.2.1, p.2]
    · rintro ⟨f,if'⟩
      obtain_dep ⟨γ,F,hg,r,if'⟩ := spec.mp if'
      exact lim.1.transitive γ hg i ((r.1.2.1 i).mpr ⟨f,if'⟩)
  have inside {i f} (hf : Rd_entry_d i f J) := (dom i).mpr ⟨f,hf⟩
  have common i j (hi : M.mem i β) (hj : M.mem j β) :
      ∃ γ F, M.mem i γ ∧ M.mem j γ ∧ Record γ F ∧ Dj_restr_d J γ F := by
    rcases lim.1.compare_eq_l Z.1 hi hj with rfl | ij | ji
    · balance via []
    · exact (around j hj).imp fun γ ⟨F,hg,hj',r,p⟩ => ⟨F,(lim.1.mem hg).transitive j hj' i ij,hj',r,p⟩
    · exact (around i hi).imp fun γ ⟨F,hg,hi',r,p⟩ => ⟨F,hi',(lim.1.mem hg).transitive i hi' j ji,r,p⟩
  refine ⟨J,⟨fn,dom,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i f c X A R d Y B S hf
    obtain_dep ⟨γ,F,_,hi,r,p⟩ := around i (inside hf)
    balance [r.1.2.2.1, p.2]
  · intro i j f g p q hf hg
    obtain_dep ⟨γ,F,hi,hj,r,rs⟩ := common i j (inside hf) (inside hg)
    exact r.1.2.2.2.1 i j f g p q ((rs.2 i f).mpr ⟨hi,hf⟩) ((rs.2 j g).mpr ⟨hj,hg⟩)
  · intro i f a b hf
    obtain_dep ⟨γ,F,_,hi,r,p⟩ := around i (inside hf)
    balance [r.1.2.2.2.2, p.2]
  · intro i f hf
    obtain_dep ⟨γ,F,_,hi,r,p⟩ := around i (inside hf)
    balance [r.2.1, p.2]
  · intro i j f g hf hg
    obtain_dep ⟨γ,F,hi,hj,r,rs⟩ := common i j (inside hf) (inside hg)
    balance [r.2.2.1, rs.2]
  · intro i f hf ol
    obtain_dep ⟨γ,F,hg,hi,r,p⟩ := around i (inside hf)
    obtain_dep ⟨C,P₀,P,hC,c₀,c₁,copy⟩ := r.2.2.2 i f ((p.2 i f).mpr ⟨hi,hf⟩) ol
    exact ⟨C,P₀,P,⟨hC.1,fun a b => (hC.2 a b).trans (and_congr_right fun ha =>
      (p.2 a b).trans (and_iff_right ((lim.1.mem hg).transitive i hi a ha)))⟩,c₀,c₁,copy⟩

end YesMetaZFC.SetTheory.InnerModel
