import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWitnessChain

/-! # 可截取的多值关系按首个见证选值

把 ⟨⟨i,y⟩,v⟩ 视为输入 i 的一个成功包。依规范序比较整包，
在每个非空纤维中只保留最早的一个。在包含一批待检验包的有序微层内，
较早的包全部可见，所以这个筛选仍可截取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

set_predicate Ra_packet_d / ra_packet_m (X w i y) in M using (Extensional M) :=
  ⟪∃ q ∈ X, ∃ v ∈ X, kpair0_sat_l(w,q,v) ∧ kpair0_sat_l(q,i,y)⟫

set_predicate Ra_request_d / ra_request_m (X H i w) in M using (Extensional M) :=
  ⟪w ∈ H ∧ ∃ y ∈ X, Ra_packet_d(X,w,i,y)⟫

set_predicate Ra_lead_d / ra_lead_m (X H L w) in M using (Extensional M) :=
  ⟪∃ i ∈ X, Ra_request_d(X,H,i,w) ∧
    ∀ v ∈ X, rd_entry0_sat_l(v,w,L) → ¬ Ra_request_d(X,H,i,v)⟫

private theoremₛ ra_request_delta_l {d} (X H i w : Term d) :
    (ra_request_m X H i w).IsDelta0 :=
  .conj (.mem ..) (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)))))

private theoremₛ ra_lead_delta_l {d} (X H L w : Term d) : (ra_lead_m X H L w).IsDelta0 :=
  .existsMem _ (.conj (ra_request_delta_l ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (ra_request_delta_l ..)))))

theoremₛ Ra_packet_d.unique_l (a : Ra_packet_d X w i y) (b : Ra_packet_d U w j z) :
    i = j ∧ y = z := by
  obtain_dep ⟨q,_,_,_,tag,pair⟩ := a
  obtain_dep ⟨r,_,_,_,code,other⟩ := b
  chaseₛ

theoremₛ Ra_packet_d.local_l (tv : M.TransitiveSet V) (wv : M.mem w V) (a : Ra_packet_d X w i y) :
    M.mem i V ∧ M.mem y V ∧ Ra_packet_d V w i y := by
  obtain_dep ⟨q,_,v,_,tag,pair⟩ := a
  balance via [tag.mem_l, pair.mem_l]

private theoremₛ ra_lead_window_l (tv : M.TransitiveSet V) (seg : Rw_end_d V R X L)
    (cut : Ra_cut_d H V T) (wv : M.mem w V) :
    Ra_lead_d X H L w ↔ Ra_lead_d V T R w := by
  have same {v i} (vv : M.mem v V) : Ra_request_d X H i v ↔ Ra_request_d V T i v := by
    constructor
    · rintro ⟨vh,y,_,packet⟩
      have ⟨_,yv,h⟩ := packet.local_l tv vv
      exact ⟨(ra_cut_iff_l.mp cut v).mpr ⟨vv,vh⟩,y,yv,h⟩
    · rintro ⟨vt,y,yv,q,qv,u,uv,tag,pair⟩
      exact ⟨((ra_cut_iff_l.mp cut v).mp vt).2,y,seg.1 _ yv,q,seg.1 _ qv,u,seg.1 _ uv,tag,pair⟩
  constructor
  · rintro ⟨i,_,yes,no⟩
    obtain_dep ⟨y,_,packet⟩ := yes.2
    refine ⟨i,(packet.local_l tv wv).1,(same wv).mp yes,?_⟩
    exact fun v vv vw h => no v (seg.1 _ vv) ((seg.2 v w wv).mpr ⟨vv,vw⟩) ((same vv).mpr h)
  · rintro ⟨i,iv,yes,no⟩
    refine ⟨i,seg.1 _ iv,(same wv).mpr yes,?_⟩
    intro v _ vw h
    have ⟨vv,lt⟩ := (seg.2 v w wv).mp vw
    exact no v vv lt ((same vv).mp h)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Ra_closed_d.lead_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (cl : Ra_closed_d H X) :
    ∃ P, Ra_closed_d P X ∧ ∀ w, M.mem w P ↔ M.mem w X ∧ Ra_lead_d X H L w := by
  obtainₛ P,read := ⟪w ∈ X | Ra_lead_d(X,H,L,w)⟫
  refine ⟨P,⟨cl.1,?_⟩,read⟩
  intro D dx E cap
  obtain_dep ⟨V,R,vx,rx,dv,tv,_,seg⟩ := ja_order_window_l Z oa lx og ord dx
  obtain_dep ⟨T,cut⟩ := ra_cut_exists_l k H V
  have tx := cl.2 _ vx T cut
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ra_lead_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ ra_lead_delta_l .. }
  let η : Env M 3 := ⟨Fin.cases V (Fin.cases T (fun _ => R)),fun _ => X⟩
  have sat w : φ.denote η w ↔ Ra_lead_d V T R w := readₛ ra_lead_sat_l Z.1 ..
  obtain_dep ⟨Q,qx,hq⟩ := ja_separation_l Z oa lx dx φ η (Fin.cases vx (Fin.cases tx (fun _ => rx)))
  have eq : E = Q := by
    refine Z.1.eq_of_same_members E Q fun w => (ra_cut_iff_l.mp cap w).trans (Iff.trans ?_ (hq w).symm)
    exact and_congr_right fun wd => (read w).trans ((and_iff_right (seg.1 _ (tv D dv w wd))).trans
      ((ra_lead_window_l tv seg cut (tv D dv w wd)).trans (sat w).symm))
  exact eq.symm ▸ qx

/-- 定义域保持不变。每次返回一份实际解，且原来单值的输入仍返回同一解。 -/
theoremₛ Ra_closed_d.choose_witness_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (cl : Ra_closed_d H X) :
    ∃ P G, M.MemberSubset P X ∧ Ra_closed_d P X ∧ Ra_witness_d X P G ∧ M.IsSetFunction I G ∧
      (∀ i y, Rd_entry_d i y G → ∃ w, M.mem w X ∧ M.mem w H ∧ Ra_packet_d X w i y) ∧
      ∀ i y w, M.mem w X → M.mem w H → Ra_packet_d X w i y → ∃ z, Rd_entry_d i z G := by
  obtain_dep ⟨γ,L,og,ord⟩ := ja_order_rep_l Z oa lx
  have wo := (ra_order_coherence_l K og ord).2.1
  have tr := ja_value_trans_l K lx
  obtain_dep ⟨P,cp,lead⟩ := cl.lead_l Z oa lx og ord
  obtainₛ G,read := ⟪q ∈ X | ∃ w ∈ P, ∃ v ∈ X, kpair0_sat_l(w,q,v)⟫
  have proj : Ra_witness_d X P G := by
    intro q
    constructor
    · rintro h
      obtain_dep ⟨_,w,wp,v,_,tag⟩ := (read q).mp h
      exact ⟨w,((lead w).mp wp).1,wp,v,tag⟩
    · rintro ⟨w,wx,wp,v,tag⟩
      obtain ⟨qx,vx⟩ := tag.mem_l M tr wx
      exact (read q).mpr ⟨qx,w,wp,v,vx,tag⟩
  let F := fun w i => Ra_request_d X H i w
  have chosen {i y} (iy : Rd_entry_d i y G) :
      ∃ w, Rw_fiber_min_d F X L w i ∧ Ra_packet_d X w i y := by
    obtain_dep ⟨q,iy,qg⟩ := iy
    obtain_dep ⟨qx,w,wp,v,vx,tag⟩ := (read q).mp qg
    have pack : Ra_packet_d X w i y := ⟨q,qx,v,vx,tag,iy⟩
    obtain_dep ⟨wx,j,_,req,min⟩ := (lead w).mp wp
    obtain_dep ⟨z,_,other⟩ := req.2
    obtain rfl := (pack.unique_l other).1
    exact ⟨w,⟨wx,req,min⟩,pack⟩
  refine ⟨P,G,fun w h => ((lead w).mp h).1,cp,proj,⟨?_,?_⟩,?_,?_⟩
  · intro q qg
    obtain_dep ⟨_,w,wp,v,_,tag⟩ := (read q).mp qg
    obtain_dep ⟨_,i,_,⟨_,y,_,r,_,_,_,code,iy⟩,_⟩ := (lead w).mp wp
    exact ⟨i,y,(kpair_injective_l M code tag).1 ▸ iy⟩
  · intro i y z iy iz
    obtain_dep ⟨w,first,pack⟩ := chosen iy
    obtain_dep ⟨v,second,other⟩ := chosen iz
    obtain rfl := rw_fiber_min_unique_l k wo first second
    exact (pack.unique_l other).2
  · intro i y iy
    obtain_dep ⟨w,first,pack⟩ := chosen iy
    exact ⟨w,first.1,first.2.1.1,pack⟩
  · intro i y w wx wh pack
    obtain ⟨ix,yx,_⟩ := pack.local_l tr wx
    let φ : Delta0BinarySchema 2 := {
      code := closedₛ ra_request_m (.bound 2) (.bound 3) .newest (.bound 1)
      delta0 := deltaₛ ra_request_delta_l .. }
    let η : Env M 2 := ⟨Fin.cases X (fun _ => H),fun _ => X⟩
    have sat w i : φ.denote η w i ↔ Ra_request_d X H i w := readₛ ra_request_sat_l Z.1 ..
    obtain_dep ⟨u,ux,ok,min⟩ := rw_fiber_min_exists_l k φ η wo ⟨w,wx,(sat w i).mpr ⟨wh,y,yx,pack⟩⟩
    have req := (sat u i).mp ok
    have up := (lead u).mpr ⟨ux,i,ix,req,fun v vx vu a => min v vx vu ((sat v i).mpr a)⟩
    obtain_dep ⟨z,_,q,qx,v,vx,tag,pair⟩ := req.2
    exact ⟨z,q,pair,(read q).mpr ⟨qx,u,up,v,vx,tag⟩⟩

/-- 只控制有唯一结果的输入。其余输入上的多解仍可任选最早的成功包。 -/
theoremₛ Ra_power_cut_d.witness_bound_l (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (s : Ra_power_cut_d A ν U κ α X) (cl : Ra_closed_d H X) :
    (∃ C, Ra_approach_d k κ ν U C) ∨
    ∃ b, M.mem b ν ∧ ∀ i y, M.mem i κ → M.mem y ν →
      (∃ w, M.mem w X ∧ M.mem w H ∧ Ra_packet_d X w i y) →
      (∀ z w, M.mem w X → M.mem w H → Ra_packet_d X w i z → z = y) → M.mem y b := by
  obtain_dep ⟨P,G,_,cp,proj,fn,actual,has⟩ := cl.choose_witness_l Z s.ordinal s.level
  by_cases un : Ra_unbounded_d κ ν G
  · obtain_dep ⟨B,chain,_⟩ := ja_witness_chain_l Z s.ordinal s.level cp proj fn un
    exact .inl (s.approach_l Z lk lim chain hw lim.1 lu ht kn num)
  refine .inr (Classical.byContradiction fun no => un ?_)
  intro a an
  obtain_dep ⟨b,bn,ab⟩ := lim.2.2 a an
  apply Classical.byContradiction
  intro out
  refine no ⟨b,bn,?_⟩
  rintro i y ik yn ⟨w,wx,wh,pack⟩ uniq
  obtain_dep ⟨z,iz⟩ := has i y w wx wh pack
  obtain_dep ⟨v,vx,vh,pair⟩ := actual i z iz
  obtain rfl := uniq z v vx vh pair
  rcases lim.1.compare_eq_l Z.1 yn an with eq | lt | gt
  · exact eq.symm ▸ ab
  · exact (lim.1.mem bn).transitive a ab _ lt
  · exact (out ⟨i,ik,_,yn,iz,gt⟩).elim

end YesMetaZFC.SetTheory.InnerModel
