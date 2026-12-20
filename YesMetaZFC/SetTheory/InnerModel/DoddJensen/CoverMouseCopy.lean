import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseLow
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClosedIteration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 在任意同长迭代上复制低表

长度取早期壳自行选出的实际序数，无须它在第二次坍塌的定义域中。
两条迭代箭头各自固定低秩部分，复制方块因而在每张低表上退化为原来的图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω A σ d X U e P R i b Y V : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (m : Lr_map_d k ω A σ Φ)
  (de : Rd_entry_d d e σ) (xp : Rd_entry_d X P σ) (ur : Rd_entry_d U R σ)
  (sub : M.MemberSubset U X) (tar : M.MemberSubset R P)
include hw m de xp ur sub tar

omit sub tar in
private theoremₛ lr_mouse_restrict_l {c T a S} (sx : Dj_stage_d d X U) (sp : Dj_stage_d e P R)
    (src : Spred_d I c X U T) (dst : Spred_d I a P R S) :
    ∃ f, M.IsRestrictionOf I f σ X ∧ Spred_s0map_d I c T a S f src.1 dst.1 ∧ Rd_entry_d d e f := by
  obtain_dep ⟨p,G,q,W,H,tw,x,y,map,_⟩ := m.graph
  obtainₛ z,zero := ⟪∅[M]⟫
  have g : Spred_s0map_d I p G q H σ x.1 y.1 :=
    ⟨map.1,fun φ hc _ => smap_source_l I Z hw x.1 y.1 map φ hc⟩
  obtain_dep ⟨_,_,lx⟩ := sx.level
  obtain_dep ⟨_,_,lp⟩ := sp.level
  obtain_dep ⟨f,keep,res⟩ := g.restrict_l Z (x.empty_pred_l I zero) (y.empty_pred_l I zero)
    m.trans tw xp ur src dst (ja_value_trans_l K lx) (ja_value_trans_l K lp)
  exact ⟨f,res,keep.s0_l I,(res.2 d e).mpr ⟨sx.index,de⟩⟩

/-- 末阶段总能复制。即使只知道一张低表在末层里，它也来自根，
所以它的实际复制值仍是 σ 的值。 -/
theoremₛ Dj_iterate_d.copy_low_l (it : Dj_iterable_d k e P R) (run : Dj_iterate_d k d X U i b Y V) :
    ∃ c T W q, Dj_iterate_d k e P R i c T W ∧ Ra_delta_map_d k Y T q ∧
      ∀ ⦃x y⦄, M.mem x Y → Dj_low_table_d d x → Rd_entry_d x y σ → Rd_entry_d x y q := by
  obtain_dep ⟨α,L,Q,G,D,H,a,S,step,rec₀,si⟩ := run
  have h := (dj_history0_iff_l k).mp rec₀
  obtain_dep ⟨L',Q',G',D',H',rec₁⟩ := it α h.diagram.order.ordinal
  have t := (dj_history0_iff_l k).mp rec₁
  obtain rfl := dj_copy_order_l k (h.elementary_l Z) (t.elementary_l Z)
  have ia := step.predecessor_mem
  obtain_dep ⟨c,T,W,a',S',ti⟩ := t.at_l ia
  obtainₛ z,zero := ⟪∅[M]⟫
  obtain_dep ⟨c₀,S₀,hz⟩ := h.root_at_l ⟨i,ia⟩ zero
  obtain_dep ⟨c₁,S₁,tz⟩ := t.root_at_l ⟨i,ia⟩ zero
  have sx := (h.stages _ _ _ _ _ _ hz).1
  have sp := (t.stages _ _ _ _ _ _ tz).1
  have src := h.trace_model_l Z sub hz
  have dst := t.trace_model_l Z tar tz
  obtain_dep ⟨f,res,emb,fe⟩ := lr_mouse_restrict_l Z hw m de xp ur sx sp src.2 dst.2
  obtain_dep ⟨J,record⟩ := dj_copy_record_exists_l Z h t sx sp src dst emb fe
  have copy := (dj_copy_check_iff_l Z h t).mp record.1
  have za := h.diagram.order.ordinal.empty_mem_of_nonempty k ⟨i,ia⟩ zero
  obtain_dep ⟨f',zf⟩ := (copy.domain z).mp za
  have same := record.2.1 z f' zf zero
  subst f'
  obtain_dep ⟨q,iq⟩ := (copy.domain i).mp ia
  have left := (h.trace_model_l Z sub si).2
  have right := (t.trace_model_l Z tar ti).2
  have arrow := copy.stages i q a Y V S a' T W S' iq si.2.2.1 ti.2.2.1 left right
  obtain_dep ⟨_,_,ly⟩ := (h.stages _ _ _ _ _ _ si).1.level
  obtain_dep ⟨_,_,lt⟩ := (t.stages _ _ _ _ _ _ ti).1.level
  refine ⟨c,T,W,q,t.iterate_l Z ti,
    ⟨arrow.inject,fun {_ _} => arrow.base_l I k left right (ja_value_trans_l K ly)
      (ja_value_trans_l K lt)⟩,?_⟩
  have zi := (h.diagram.order.ordinal.compare_eq_l Z.1 za ia).elim Or.inl
    fun r => r.elim Or.inr fun iz => (zero i iz).elim
  obtain_dep ⟨u,hu⟩ := h.map_l za ia zi
  obtain_dep ⟨v,tv⟩ := t.map_l za ia zi
  obtain_dep ⟨B,rank⟩ := ZF.v_exists_l I Z sx.ordinal
  obtain_dep ⟨C,rank'⟩ := ZF.v_exists_l I Z sp.ordinal
  intro x y xy low edge
  have delta {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed) := m.delta_l Z hw φ hc hd
  have low' : Dj_low_table_d e y := by transferₛ from low via delta using [de,edge,dj_low_table_delta_l]
  have fix := h.low_rank_l Z hu hz si (.inr rfl) rank x (low.rank_l Z sx.limit_l (fun _ h => h) rank)
  have fix' := t.low_rank_l Z tv tz ti (.inr rfl) rank' y (low'.rank_l Z sp.limit_l (fun _ h => h) rank')
  have xx := fix.1.mpr xy
  exact copy.square z i f q u v zf iq hu tv x y x y ((res.2 x y).mpr ⟨xx,edge⟩)
    (fix.2 xx) (fix'.2 ((m.mem_l Z hw edge xp).mp xx))

end YesMetaZFC.SetTheory.InnerModel
