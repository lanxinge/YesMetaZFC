import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformTable

/-! # 低初段上检验整表的正确性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e f i x a r V n z t h D q p u v w u' v' : M.Domain}
variable {E Q s T N σ κ θ K O : M.Domain}

variable {Φ Ψ : M.Domain → M.Domain → Prop} {g : Ru_kind M}

/-- 与检验所用的有序初段无关的成功条件。u 在当前参数处只能读出 w。 -/
def Rk_success_d (X D σ : M.Domain) (Φ Ψ : M.Domain → M.Domain → Prop) (x a w : M.Domain) : Prop :=
  M.mem w X ∧ Ψ w x ∧ ∃ i, M.mem i σ ∧ ∃ u, M.mem u X ∧ KPair_d M a i u ∧
    Φ u w ∧ (∀ v, M.mem v X → Φ u v → v = w) ∧
    ∃ q, M.mem q X ∧ ∃ t, M.mem t X ∧ Rth_at_d D i q t ∧ Rd_triple_d w i q t

variable (e : Extensional M) in
/-- 先查成功与多值两列，再在整个核验域比较另外两列。 -/
set_predicate Rk_pass_d / rk_pass_m (O N E T V a) in M using e :=
  ⟪a ∈ O ∧ ∃ i ∈ V, ∃ u ∈ V, kpair0_sat_l(a,i,u) ∧ u ∉ N ∧
    ∀ z ∈ V, ∃ r ∈ V, kpair0_sat_l(r,u,z) ∧ (r ∈ E ↔ r ∈ T)⟫

theoremₛ rk_pass_delta_l {n} (O N E T V a : Term n) : (rk_pass_m O N E T V a).IsDelta0 :=
  .conj (.mem ..) <| .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <|
    .conj (.neg (.mem ..)) <| .forallMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) (.iff (.mem ..) (.mem ..))

/-- 同一个名字的第二个值已被排除，故任一条目都在同一个三元组上核验。 -/
theoremₛ rk_bit_iff_l {Δ : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (ux : M.mem u X) (zx : M.mem z X) (wx : M.mem w X) (ix : M.mem i X)
    (qx : M.mem q X) (tx : M.mem t X) (uz : KPair_d M r u z) (tag : Rd_triple_d w i q t)
    (val : Φ u w) (single : ∀ v, M.mem v X → Φ u v → v = w) :
    Rk_bit_d X Φ Δ r p ↔ Δ i q t z := by
  refine ⟨?_,fun h => ⟨u,ux,z,zx,w,wx,i,ix,q,qx,t,tx,⟨uz,tag⟩,val,h⟩⟩
  rintro ⟨_,_,_,_,v,vx,_,_,_,_,_,_,⟨pair,key⟩,v',h⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M uz pair
  obtain rfl := single v vx v'
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l key
  exact h

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (lev : Rth_level_d k ω c X θ n D σ) (prior : Rk_prev_d k ω c X θ D g)
    (tv : M.TransitiveSet V) (cv : Rd_closed_d V) (wv : M.MemberSubset ω V)
    (vx : M.mem V X) (tr : M.TransitiveSet X) (xx : M.mem x X) (pair : KPair_d M p V x)
    (data : Rk_data_d k ω c X σ g Φ Ψ O N E T V p f κ)
include Z hw ot lev prior tv cv wv vx tr xx pair data

/-- 大小初段对同一候选码的判断一致。所有合法条目都落在检验域，
多余的域外条目已由第一列的包含条件排除。 -/
theoremₛ Rk_data_d.pass_l (cap : ∀ i, M.mem i V → M.IsOrdinal i → M.mem i κ)
    (av : M.mem a V) : Rk_pass_d O N E T V a ↔ ∃ w, Rk_success_d X D σ Φ Ψ x a w := by
  have os := lev.unfold_l.2.1.ordinal_l ot
  have inside := tr _ vx
  have check {i u w q t} (iv : M.mem i V) (uv : M.mem u V)
      (wx : M.mem w X) (qx : M.mem q X) (tx : M.mem t X)
      (tag : Rd_triple_d w i q t) (val : Φ u w) (single : ∀ v, M.mem v X → Φ u v → v = w)
      {z r} (zv : M.mem z V) (rv : M.mem r V) (uz : KPair_d M r u z) :
      (M.mem r E ↔ M.mem z t) ∧ (M.mem r T ↔ Rk_line_d k ω c X g i q z) := by
    have bit {Δ : M.Domain → M.Domain → M.Domain → M.Domain → Prop} :=
      rk_bit_iff_l (p := p) (Δ := Δ) (inside _ uv) (inside _ zv) wx (inside _ iv) qx tx uz tag val single
    exact ⟨((data.2.2.1.2.2 _).trans (and_iff_right rv)).trans bit,
      ((data.2.2.2.2.2 _).trans (and_iff_right rv)).trans bit⟩
  constructor
  · rintro ⟨ok,i,iv,u,uv,iu,uniq,all⟩
    haveₛ⟨_,_,_,_,w,wx,q,qx,t,tx,_,_,_,_,⟨key,pack,tag,oi,sub⟩,val,yes⟩ :=
      ((data.1.2.2 a).mp ok).2
    obtain ⟨rfl,rfl⟩ := I.injective iu key
    obtain ⟨rfl,rfl⟩ := I.injective pair pack
    have single v (vv : M.mem v X) (vv' : Φ u v) : v = w := Classical.byContradiction fun neq =>
      uniq ((data.2.1.2.2 _).mpr ⟨uv,w,wx,v,vv,neq,val,vv'⟩)
    have low := os.transitive _ data.1.1 _ (cap i iv oi)
    haveₛ⟨Q,qX,hit⟩ := lev.unfold_l.2.1.2 _ low _ qx
    have tab := ((lev.entry_l Z hw ot).mp hit).2.2.2
    have small := tab.bounded_l Z hw cv wv (tv _ iv)
    have eq := Z.1.eq_of_same_members t Q fun z => by
      by_cases zv : M.mem z V
      · haveₛ⟨r,rv,uz,same⟩ := all _ zv
        haveₛ⟨mem,line⟩ := check iv uv wx qx tx tag val single zv rv uz
        exact mem.symm.trans (same.trans (line.trans (prior.row.read_l hit).symm))
      exact iff_of_false (fun h => zv (sub _ h)) (fun h => zv (small _ h))
    exact ⟨w,wx,yes,i,low,u,inside _ uv,iu,val,single,q,qx,t,tx,eq.symm ▸ hit,tag⟩
  rintro ⟨w,wx,yes,i,low,u,ux,iu,val,single,q,qx,t,tx,hit,tag⟩
  obtain ⟨iv,uv⟩ := iu.mem_l M tv av
  have tab := ((lev.entry_l Z hw ot).mp hit).2.2.2
  have sub := tab.bounded_l Z hw cv wv (tv _ iv)
  refine ⟨(data.1.2.2 _).mpr ⟨av,i,inside _ iv,u,ux,w,wx,q,qx,t,tx,V,vx,x,xx,
    ⟨iu,pair,tag,os.mem low,sub⟩,val,yes⟩,i,iv,u,uv,iu,?_,?_⟩
  · intro bad
    haveₛ⟨_,s,sx,v,vx',neq,us,u'⟩ := (data.2.1.2.2 _).mp bad
    exact neq ((single _ vx' u').trans (single _ sx us).symm)
  intro z zv
  haveₛ⟨r,rv,uz⟩ := cv.pair_l k uv zv
  haveₛ⟨mem,line⟩ := check iv uv wx qx tx tag val single zv rv uz
  exact ⟨r,rv,uz,mem.trans ((prior.row.read_l hit).trans line.symm)⟩

end YesMetaZFC.SetTheory.InnerModel
