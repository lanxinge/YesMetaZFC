import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedAgreement

/-! # 同一扩张子在两个源上的低层一致性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' P x y b δ A V z h H D F p u v E B : M.Domain}
variable {L Q T W N π K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (lv : InnerModel.Ja_value_d P b V) (left : Eg_edge_d k ω X Y j d L F)
    (right : Eg_edge_d k ω N W π d L F) (low : Ra_agree_d d V X)
    (old : Ra_agree_d d V N)
include Z hw ob lv left right low old

/-- 同一行从两个源作实际超幂。只要 V 在两边都是 d 的低层，
即使支撑界在两边都严格低于临界点像，两图在 V 上也逐点相同。 -/
theoremₛ Eg_edge_d.agreement_l (x : M.Domain) (xv : M.mem x V) (y : M.Domain) :
    Rd_entry_d x y j ↔ Rd_entry_d x y π := by
  haveₛ⟨d',crit,bound⟩ := left.critical
  haveₛ⟨δ,other,wide⟩ := right.critical
  haveₛ⟨C,h,cv,tc,xc,_⟩ := low.small x xv
  haveₛ⟨T,_,ct⟩ := right.map.inject.1.2.2 C (old.sub _ cv)
  haveₛ⟨u,_,xu⟩ := left.map.inject.1.2.2 x (low.sub _ xv)
  haveₛ⟨v,_,xv'⟩ := right.map.inject.1.2.2 x (old.sub _ xv)
  have p := eg_parallel_constant_l Z hw ob lv low left.src left.map old.sub right.src right.map
    cv xc xu xv' L
  have names z (zt : M.mem z T) := right.hull.named_l Z hw ob lv old right.src right.map
    other.image right.target wide cv ct zt
  have eq := p.equal_l Z hw ob lv low left.src left.map crit.image old.sub right.src right.map
    other.image bound wide left.trace right.trace left.target left.hull cv tc ct names
  balance via [left.map.inject.1.1,right.map.inject.1.1]

/-- 若两个源在 C 上的截面相同，目标在整个 j(C) 上的截面也相同。
对低截面作一次幂集回收，所以 V 本身不必以任一侧的谓词生成。 -/
theoremₛ Eg_edge_d.cut_agreement_l (cl : Ra_closed_d A X)
    (fin : Ra_fin_map_d k X A Y B j) (next : Ra_fin_map_d k N Q W D π)
    (cv : M.mem C V) (ce : Rd_entry_d C E j)
    (same : ∀ x, M.mem x C → (M.mem x A ↔ M.mem x Q)) :
    Rd_entry_d C E π ∧ ∀ y, M.mem y E → (M.mem y B ↔ M.mem y D) := by
  have agree := left.agreement_l Z hw ob lv right low old
  have cp := (agree _ cv _).mp ce
  haveₛ⟨H,cut⟩ := ra_cut_exists_l k A C
  have hx := cl.2 _ (low.sub _ cv) _ cut
  have hv := low.subset_l k (ja_value_closed_l K ob lv).1 cl.1 cv hx (fun _ h => (cut.1 _ h).1)
  have both : Ra_cut_d Q C H := by
    rw [ra_cut_iff_l]
    exact fun x => ((ra_cut_iff_l.mp cut) x).trans (and_congr_right (same x))
  haveₛ⟨T,_,ht⟩ := left.map.inject.1.2.2 _ hx
  have xt := fin.cut ce ht cut
  have yt := next.cut cp ((agree _ hv _).mp ht) both
  exact ⟨cp,fun y ye => ⟨fun h => (yt.1 _ (xt.2 y ye h)).2,fun h => (xt.1 _ (yt.2 y ye h)).2⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
