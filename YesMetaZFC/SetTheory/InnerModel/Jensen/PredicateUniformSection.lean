import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformNumbered

/-! # 低级关系在任意小域上的统一截面
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S f i y a b A V n z t h D p u v w α : M.Domain}
variable {E B Q T σ κ θ K : M.Domain}

/-- 在可单射到投射以下的集合上完整列出低级问题的答案。 -/
def Rk_slice_d (σ : M.Domain) (Φ : M.Domain → M.Domain → Prop) (S V y f κ : M.Domain) : Prop :=
  M.mem κ σ ∧ Co_inj0_d V κ f ∧ ∀ z, M.mem z S ↔ M.mem z V ∧ Φ z y

variable (k : M.Models KP) in
set_predicate Rk_copy_d / rk_copy_m (u t w Q p h S V y f κ) in M using k,k.1 :=
  ⟪kpair0_sat_l(h,f,y) ∧ kpair0_sat_l(p,u,h) ∧ rd_triple0_sat_l(w,κ,p,Q) ∧
    Co_inj0_d(V,κ,f) ∧ S ⊆ V ∧
    ∀ z ∈ V, ∃ i ∈ κ, rd_entry0_sat_l(z,i,f) ∧ (z ∈ S ↔ rd_entry0_sat_l(i,t,Q))⟫

theoremₛ rk_copy_delta_l {n} (u t w Q p h S V y f κ : Term n) :
    (rk_copy_m u t w Q p h S V y f κ).IsDelta0 :=
  .conj (kpair0_delta_l ..) <| .conj (kpair0_delta_l ..) <| .conj (rd_triple0_delta_l ..) <|
    .conj (co_inj0_delta_l ..) <| .conj (.atom ..) <| .forallMem _ <| .existsMem _ <|
    .conj (rd_entry0_delta_l ..) (.iff (.mem ..) (rd_entry0_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z in
/-- 沿同一编号读取整列。界的限制只在调用编号查询时使用，
其余部分对任意参数和固定参数完全相同。 -/
theoremₛ Rk_index_d.slice_l (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (lev : Rth_level_d k ω c X θ n D σ) (ux : M.mem u X)
    {bound : M.Domain → Prop} {Φ : M.Domain → M.Domain → Prop}
    (read : Rk_index_d X D u t bound Φ) (v : Fin 5 → M.Domain) (inside : ∀ i, M.mem (v i) X) :
    (bound (v 4) ∧ Rk_slice_d σ Φ (v 0) (v 1) (v 2) (v 3) (v 4)) ↔
      ∃ w, Rg_input_d X D σ w ∧ ∃ h, M.mem h X ∧ ∃ p, M.mem p X ∧ ∃ Q, M.mem Q X ∧
        bound (v 4) ∧ Rk_copy_d u t w Q p h (v 0) (v 1) (v 2) (v 3) (v 4) := by
  constructor
  · rintro ⟨good,ks,inj,cut⟩
    haveₛ⟨h,hx,fy⟩ := cl.pair_l k (inside 3) (inside 2)
    haveₛ⟨p,px,uh⟩ := cl.pair_l k ux hx
    haveₛ⟨Q,qx,line⟩ := lev.unfold_l.2.1.2 _ ks _ px
    haveₛ⟨w,key⟩ := pc_triple_exists_l k (v 4) p Q
    refine ⟨w,⟨v 4,ks,p,px,Q,qx,line,key⟩,h,hx,p,px,Q,qx,good,fy,uh,key,inj,
      fun z h => ((cut z).mp h).1,fun z zv => ?_⟩
    haveₛ⟨i,ik,zi⟩ := inj.1.2.1 z zv
    exact ⟨i,ik,zi,((cut z).trans (and_iff_right zv)).trans
      (read (inside 3) (inside 2) fy uh good (tr _ (inside 4)) inj line z i zi).symm⟩
  rintro ⟨w,⟨a,ks,b,_,T,_,line,key⟩,h,_,p,_,Q,_,good,fy,uh,tag,inj,sub,all⟩
  have pack : Rd_triple_d w (v 4) p Q := tag
  obtain ⟨rfl,rfl,rfl⟩ := pack.unique_l key
  refine ⟨good,ks,inj,fun z => ?_⟩
  by_cases zv : M.mem z (v 1)
  · haveₛ⟨i,_,zi,yes⟩ := all _ zv
    exact (yes.trans (read (inside 3) (inside 2) fy uh good (tr _ (inside 4)) inj line z i zi)).trans
      (and_iff_right zv).symm
  exact iff_of_false (fun h => zv (sub _ h)) (fun h => zv h.1)

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include prior
variable (ot : M.IsOrdinal θ)
    (lev : Rth_level_d k ω c X θ n D σ) {Φ : M.Domain → M.Domain → Prop}
    (test : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1)))
include ot lev test

/-- 截面的图只查一次整表。对域内的每个编号同时核验阳性和阴性答案。 -/
theoremₛ Rk_prev_d.slice_l :
    Rg_def_d hs D σ (n := 5) (fun v => Rk_slice_d σ Φ (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨u,t,ux,tx,read⟩ := prior.indexed_l Z hw oa lx hs cl (Φ := Φ) test
  have mat : Rs_def_d hs (n := 9) (fun v =>
      M.IsOrdinal (v 8) ∧ Rk_copy_d u t (v 3) (v 0) (v 1) (v 2) (v 4) (v 5) (v 6) (v 7) (v 8)) :=
    rs_delta_l Z hs tr envₛ[u,t] (by rowₛ)
      (set! (Q p h w S V y f κ u t) ⟪⌜KP.ord0_m⌝ₚ(κ) ∧ ⌜rk_copy_m⌝ₚ(u,t,w,Q,p,h,S,V,y,f,κ)⟫)
      (.conj (KP.ord0_delta_l ..) (rk_copy_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (KP.ord0_sat_l k ..) (rk_copy_sat_l k ..)))
  have ord := lev.unfold_l.2.1.ordinal_l ot
  exact ⟨_,mat.exists_l.exists_l.exists_l,fun v inside =>
    (and_iff_right_of_imp fun h => ord.mem h.1).symm.trans (read.slice_l Z tr cl.1 lev ux v inside)⟩

/-- 取查询列的纤维，再沿实际的编号取原像，得到载体内的答案集合。 -/
theoremₛ Rk_prev_d.slice_exists_l (yx : M.mem y X) (fx : M.mem f X)
    (kx : M.mem κ X) (ks : M.mem κ σ) (inj : Co_inj0_d V κ f) :
    ∃ S, M.mem S X ∧ Rk_slice_d σ Φ S V y f κ := by
  haveₛ⟨u,t,ux,tx,read⟩ := prior.indexed_l Z hw oa lx hs cl (Φ := Φ) test
  haveₛ⟨h,hx,fy⟩ := cl.1.pair_l k fx yx
  haveₛ⟨p,px,uh⟩ := cl.1.pair_l k ux hx
  haveₛ⟨Q,qx,line⟩ := lev.unfold_l.2.1.2 _ ks _ px
  haveₛ⟨E,ex,cut⟩ := cl.1.exists_l k .fiber qx tx qx
  obtainₛ S,sep := ⟪z ∈ V | ∃ i ∈ E, rd_entry0_sat_l(z,i,f)⟫
  have fn := (co_inj0_iff_l k).mp inj
  have law z := (sep z).trans (and_iff_right_of_imp fun ⟨_,_,zi⟩ => fn.1.input_mem_of_pairMember zi)
  have code := read fx yx fy uh ((lev.unfold_l.2.1.ordinal_l ot).mem ks)
    (ja_value_trans_l K lx _ kx) inj line
  refine ⟨S,ja_preimage_mem_l Z oa lx fx ex law,ks,inj,fun z => (sep z).trans (and_congr_right fun zv => ?_)⟩
  refine ⟨fun ⟨i,ie,zi⟩ => (code _ _ zi).mp ((cut i).mp ie),fun yes => ?_⟩
  haveₛ⟨i,_,zi⟩ := inj.1.2.1 _ zv
  exact ⟨i,(cut i).mpr ((code _ _ zi).mpr yes),zi⟩

end YesMetaZFC.SetTheory.InnerModel
