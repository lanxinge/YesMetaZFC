import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWitnessWindow
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachability

/-! # 可顺从见证的投影

若一张共尾部分图正好投影自可顺从的见证谓词，按规范序逐份读入见证。
相同的部分图允许连续出现多次，图的包含关系仍能准确恢复其整段历史。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r s j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

set_predicate Ra_witness_d / ra_witness_m (U H G) in M :=
  ⟪∀ q, q ∈ G ↔ ∃ w ∈ U, w ∈ H ∧ ∃ v, kpair_sat_l(w,q,v)⟫

private theoremₛ ra_report_unique_l (e : Extensional M) (a : Ra_report_d U H L t p)
    (b : Ra_report_d U H L t q) : p = q :=
  e.eq_of_same_members p q fun x => (a x).trans (b x).symm

theoremₛ ja_witness_chain_l (oc : M.IsOrdinal c) (lu : Ja_value_d A c U)
    (cl : Ra_closed_d H U) (proj : Ra_witness_d U H G) (fn : M.IsSetFunction I G)
    (un : Ra_unbounded_d κ θ G) :
    ∃ B, Ra_chain_d k κ θ U B ∧ M.IsUnionOf G B := by
  obtain_dep ⟨γ,L,og,ord⟩ := ja_order_rep_l Z oc lu
  have wo := (ra_order_coherence_l K og ord).2.1
  have tr := ja_value_trans_l K lu
  have cmp {s t} (su : M.mem s U) (tu : M.mem t U) : Ra_prior_d L s t ∨ Ra_prior_d L t s := by
    rcases wo.linear.2.2 s su t tu with eq | st | ts
    · exact .inl (.inl (Z.1.eq_of_same_members s t eq))
    · exact .inl (.inr st)
    · exact .inr (.inr ts)
  have window t (tu : M.mem t U) := ja_witness_window_l Z oc lu og ord cl tu
  obtainₛ B,read := ⟪p ∈ U | ∃ s ∈ U, Ra_report_d(U,H,L,s,p)⟫
  have reports : Ra_reports_d U H L B := by
    intro p
    refine (read p).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain_dep ⟨s,su,a⟩ := h
    obtain_dep ⟨D,du,_,q,qd,b⟩ := window s su
    exact ra_report_unique_l Z.1 b a ▸ tr D du q qd
  have join : M.IsUnionOf G B := by
    intro q
    constructor
    · intro qg
      obtain_dep ⟨w,wu,wh,v,wq⟩ := (proj q).mp qg
      obtain_dep ⟨_,_,_,p,_,a⟩ := window w wu
      exact ⟨p,(reports p).mpr ⟨w,wu,a⟩,(a q).mpr ⟨w,wu,wh,.inl rfl,v,wq⟩⟩
    · rintro ⟨p,pb,qp⟩
      obtain_dep ⟨s,_,a⟩ := (reports p).mp pb
      obtain_dep ⟨w,wu,wh,_,seq⟩ := (a q).mp qp
      exact (proj q).mpr ⟨w,wu,wh,seq⟩
  refine ⟨B,⟨?_,?_,?_,?_⟩,join⟩
  · intro p pb
    have sub : M.MemberSubset p G := fun q qp => (join q).mpr ⟨p,pb,qp⟩
    have inc {x y} (e : Rd_entry_d x y p) : Rd_entry_d x y G := e.imp fun u a => ⟨a.1,sub u a.2⟩
    exact ⟨((read p).mp pb).1,fun q h => fn.1 q (sub q h),fun i x y ix iy => fn.2 i x y (inc ix) (inc iy)⟩
  · intro p q pb qb
    obtain_dep ⟨s,su,a⟩ := (reports p).mp pb
    obtain_dep ⟨t,tu,b⟩ := (reports q).mp qb
    exact (cmp su tu).imp (fun h => a.mono_l Z wo su tu h b) (fun h => b.mono_l Z wo tu su h a)
  · intro p pb
    obtain_dep ⟨t,tu,hp⟩ := (reports p).mp pb
    obtain_dep ⟨D,du,upto,_,_⟩ := window t tu
    refine ⟨D,du,fun q => (upto q).trans ⟨?_,?_⟩⟩
    · rintro ⟨s,su,st,hq⟩
      exact ⟨(reports q).mpr ⟨s,su,hq⟩,hq.mono_l Z wo su tu st hp⟩
    · rintro ⟨qb,qp⟩
      obtain_dep ⟨s,su,hq⟩ := (reports q).mp qb
      rcases cmp su tu with st | ts
      · exact ⟨s,su,st,hq⟩
      have pq := hp.mono_l Z wo tu su ts hq
      have eq := Z.1.eq_of_same_members p q (fun x => ⟨pq x,qp x⟩)
      exact ⟨t,tu,.inl rfl,eq ▸ hp⟩
  · intro x xt
    obtain_dep ⟨i,ik,y,yt,⟨q,tag,qg⟩,xy⟩ := un x xt
    obtain_dep ⟨p,pb,qp⟩ := (join q).mp qg
    exact ⟨p,pb,i,ik,y,yt,⟨q,tag,qp⟩,xy⟩

include Z in
/-- 层上由有界公式给出的二元关系，对每个层内集合都可以取迹。
从而一次存在量词的见证可以逐项读入。 -/
theoremₛ ja_witness_l (oc : M.IsOrdinal c) (lu : Ja_value_d A c U)
    {n} (φ : Delta0BinarySchema n) (e : Env M n) (par : ∀ j, M.mem (e.bound j) U)
    (read : ∀ q, M.mem q G ↔ M.mem q U ∧ ∃ v, M.mem v U ∧ φ.toBinarySchema.denote e q v) :
    ∃ H, Ra_closed_d H U ∧ Ra_witness_d U H G := by
  obtain_dep ⟨H,rel⟩ := rw_rel_exists_l k φ e U
  have cl := (ja_value_closed_l K oc lu).1
  have tr := ja_value_trans_l K lu
  refine ⟨H,⟨cl,?_⟩,fun q => (read q).trans ⟨?_,?_⟩⟩
  · intro D du E cut
    obtain_dep ⟨T,tu,tt,dt⟩ := ja_transitive_enclosure_l Z lu du
    obtain_dep ⟨B,bu,b⟩ := ja_separation_l Z oc lu du (rw_slice_s φ) (e.push T) (Fin.cases tu par)
    have eq : B = E := by
      apply Z.1.eq_of_same_members
      intro w
      rw [b,ra_cut_iff_l.mp cut,rel,rw_slice_sat_l Z.1]
      apply and_congr_right
      intro wd
      constructor
      · rintro ⟨x,xt,y,yt,p,h⟩
        exact ⟨x,tr T tu x xt,y,tr T tu y yt,p,h⟩
      · rintro ⟨x,_,y,_,p,h⟩
        obtain ⟨xt,yt⟩ := po_pair_bound_l tt (tt D dt w wd) p
        exact ⟨x,xt,y,yt,p,h⟩
    exact eq ▸ bu
  · rintro ⟨qu,v,vu,h⟩
    obtain_dep ⟨w,tag⟩ := I.total q v
    have wu := cl .opair q v q qu vu qu w (rd_opair_value_l Z.1 tag)
    exact ⟨w,wu,(rel w).mpr ⟨q,qu,v,vu,tag,h⟩,v,tag⟩
  · rintro ⟨w,_,wh,v,p⟩
    obtain ⟨qu,vu,h⟩ := (rel.entry_l k).mp ⟨w,p,wh⟩
    exact ⟨qu,v,vu,h⟩

/-- 对前驱上的 Σ₁ 共尾部分图，所有阶段、所有历史和 club 都由模型内部构造。 -/
theoremₛ Ra_power_cut_d.sigma_one_l (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (lim : M.IsLimitOrdinal θ) (ht : Ra_height_d θ X)
    (kt : M.mem κ θ) (small : Ra_local_size_d κ θ X) (s : Ra_power_cut_d A a X κ c U)
    {n} (φ : Delta0BinarySchema n) (e : Env M n) (par : ∀ j, M.mem (e.bound j) U)
    (read : ∀ q, M.mem q G ↔ M.mem q U ∧ ∃ v, M.mem v U ∧ φ.toBinarySchema.denote e q v)
    (fn : M.IsSetFunction I G) (un : Ra_unbounded_d κ θ G) :
    ∃ C, Ra_approach_d k κ θ X C := by
  obtain_dep ⟨H,cl,proj⟩ := ja_witness_l Z s.ordinal s.level φ e par read
  obtain_dep ⟨B,chain,_⟩ := ja_witness_chain_l Z s.ordinal s.level cl proj fn un
  exact s.approach_l Z lk lim chain hw oa lx ht kt small

end YesMetaZFC.SetTheory.InnerModel
