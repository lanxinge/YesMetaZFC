import YesMetaZFC.SetTheory.Descriptive.Coding.DecoderPath
open scoped YesMetaZFC.Tactic.Slim

/-! # 编码博弈的四种实数指令

用两位标签区分添一对、第一方全部应答的并、第二方在严格初段的应答之并
及第二方在全域的应答之并。载荷留三项，第二方指令本身含有策略码。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Mc_addr_d / mc_addr_m (B K c i j r x y) in M using J :=
  ⟪i ∈ B ∧ j ∈ B ∧ r ∈ B ∧ x ∈ B ∧ y ∈ B ∧
    ∃ s ∈ B, ∃ t ∈ B, ∃ v ∈ B,
      Rp_d(K,i,j,s) ∧ Rp_d(K,x,y,t) ∧ Rp_d(K,r,t,v) ∧ Rp_d(K,s,v,c)⟫

variable {ω B K : M.Domain} (base : Baire_d I ω B) (pair : Npair_d I ω K)
include base pair

theoremₛ mc_pair_l {x y} (hx : M.mem x B) (hy : M.mem y B) :
    ∃ t, M.mem t B ∧ Rp_d I K x y t := by
  obtain ⟨t,ft,eq⟩ := rp_exists_l I hZF pair ((base.2 x).mp hx) ((base.2 y).mp hy)
  exact ⟨t,(base.2 t).mpr ft,eq⟩

theoremₛ mc_addr_l {i j r x y} (hi : M.mem i B) (hj : M.mem j B)
    (hr : M.mem r B) (hx : M.mem x B) (hy : M.mem y B) :
    ∃ c, M.mem c B ∧ Mc_addr_d I B K c i j r x y := by
  obtain ⟨s,hs,ij⟩ := mc_pair_l hZF base pair hi hj
  obtain ⟨t,ht,xy⟩ := mc_pair_l hZF base pair hx hy
  obtain ⟨v,hv,rt⟩ := mc_pair_l hZF base pair hr ht
  obtain ⟨c,hc,sv⟩ := mc_pair_l hZF base pair hs hv
  exact ⟨c,hc,hi,hj,hr,hx,hy,s,hs,t,ht,v,hv,ij,xy,rt,sv⟩

theoremₛ Mc_addr_d.injective_l {c i j r x y i' j' r' x' y'}
    (h : Mc_addr_d I B K c i j r x y) (h' : Mc_addr_d I B K c i' j' r' x' y') :
    i = i' ∧ j = j' ∧ r = r' ∧ x = x' ∧ y = y' := by
  have read {a b d e t} (ha : M.mem a B) (hb : M.mem b B) (hd : M.mem d B) (he : M.mem e B)
      (f : Rp_d I K a b t) (g : Rp_d I K d e t) := rp_injective_l I hZF.1 pair
    ((base.2 a).mp ha) ((base.2 b).mp hb) ((base.2 d).mp hd) ((base.2 e).mp he) f g
  obtain ⟨hi,hj,hr,hx,hy,s,hs,t,ht,v,hv,ij,xy,rt,sv⟩ := h
  obtain ⟨hi',hj',hr',hx',hy',s',hs',t',ht',v',hv',ij',xy',rt',sv'⟩ := h'
  obtain ⟨rfl,rfl⟩ := read hs hv hs' hv' sv sv'
  obtain ⟨er,rfl⟩ := read hr ht hr' ht' rt rt'
  obtain ⟨ei,ej⟩ := read hi hj hi' hj' ij ij'
  exact ⟨ei,ej,er,read hx hy hx' hy' xy xy'⟩

omit pair in
theoremₛ baire_distinct_l : ∃ z o, M.mem z B ∧ M.mem o B ∧ z ≠ o := by
  obtain ⟨a,_,ha⟩ := base.1.1.1
  obtain ⟨b,sb,hb⟩ := base.1.1.2 a ha
  obtainₛ z, fz, rz := ⟪ω ↦ a⟫ using I via ha
  obtainₛ o, fo, ro := ⟪ω ↦ b⟫ using I via hb
  refine ⟨z,o,(base.2 z).mpr fz,(base.2 o).mpr fo,?_⟩
  rintro rfl
  have eq : a = b := fz.1.2 a a b (by balance [rz]) (by balance [ro])
  exact KP.mem_irrefl_d (ZF.modelsKP hZF) b (eq ▸ sb.predecessor_mem)

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Mc_emit_d / mc_emit_m (B K z p c i y) in M using I :=
  ⟪∃ r x, Mc_addr_d(B,K,c,z,z,r,x,y) ∧ Rd_entry_d(x,i,p)⟫

set_predicate Mc_slot_d / mc_slot_m (B K z o p r i u) in M using I :=
  ⟪∃ x, Mc_addr_d(B,K,u,o,z,r,x,x) ∧ Rd_entry_d(x,i,p)⟫

set_predicate Mc_next_d / mc_next_m (ω B F E V L R K z o p r a d) in M using I :=
  ⟪∃ i ∈ a, ∃ u ∈ B, Mc_slot_d(B,K,z,o,p,r,i,u) ∧
    alt_reply_sat_l[false] (ω,B,F,E,V,L,R,r,u,d)⟫

set_predicate Mc_step_d / mc_step_m (ω B F E V L R K z o p γ c d) in M using I :=
  ⟪(∃ x y, Mc_addr_d(B,K,c,z,z,d,x,y)) ∨
    (∃ r, Mc_addr_d(B,K,c,z,o,r,r,r) ∧ ∃ v ∈ B, alt_reply_sat_l[true] (ω,B,F,E,V,L,R,r,d,v)) ∨
    (∃ r x, Mc_addr_d(B,K,c,o,z,r,x,x) ∧
      ∃ a ∈ γ, Rd_entry_d(x,a,p) ∧ Mc_next_d(ω,B,F,E,V,L,R,K,z,o,p,r,a,d)) ∨
    (∃ r, Mc_addr_d(B,K,c,o,o,r,r,r) ∧ Mc_next_d(ω,B,F,E,V,L,R,K,z,o,p,r,γ,d))⟫

structure Mc_decoder_d (ω B F E V L R K z o p γ H : M.Domain) : Prop where
  empty_tag : M.mem z B
  one_tag : M.mem o B
  distinct : z ≠ o
  rule : ∀ c i y, M.mem c B → M.mem i γ → M.mem y B →
    (Mc_hit_d H c i y ↔ Mc_emit_d I B K z p c i y ∨ ∃ d, M.mem d B ∧
      Mc_step_d I ω B F E V L R K z o p γ c d ∧ Mc_hit_d H d i y)

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ mc_decoder_l {ω B} (base : Baire_d I ω B) (F E V L R K p γ : M.Domain) :
    ∃ z o H, Mc_decoder_d I ω B F E V L R K z o p γ H := by
  obtain ⟨z,o,hz,ho,ne⟩ := baire_distinct_l hZF base
  letₛ Z := ⟪v ∈ (B × (γ × B as Y) as X) | ∃ c ∈ B, ∃ q ∈ Y, KPair_d(v,c,q) ∧
    ∃ i ∈ γ, ∃ y ∈ B, KPair_d(q,i,y) ∧ Mc_emit_d(B,K,z,p,c,i,y)⟫ using I
  have out c i y (hc : M.mem c B) (hi : M.mem i γ) (hy : M.mem y B) :
      Mc_hit_d Z c i y ↔ Mc_emit_d I B K z p c i y := by
    constructor
    · rintro ⟨q,pair,v,outer,hv⟩
      obtain ⟨_,c',_,q',_,outer',i',_,y',_,pair',hit⟩ := (hZ v).mp hv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M outer outer'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact hit
    · intro hit
      obtain ⟨q,pair⟩ := (I).total i y
      have hq := (hY q).mpr ⟨i,hi,y,hy,pair⟩
      obtain ⟨v,outer⟩ := (I).total c q
      exact ⟨q,pair,v,outer,(hZ v).mpr ⟨(hX v).mpr ⟨c,hc,q,hq,outer⟩,c,hc,q,hq,outer,i,hi,y,hy,pair,hit⟩⟩
  obtainₛ A, rel, edges := ⟪c, d ∈ B | Mc_step_d(ω,B,F,E,V,L,R,K,z,o,p,γ,c,d)⟫ using I
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l I hZF base.1 B
  obtain ⟨H,read⟩ := mc_accept_l hZF base.1 space γ A Z
  refine ⟨z,o,H,hz,ho,ne,fun c i y hc hi hy => ?_⟩
  refine (read c i y hc hi hy).trans (or_congr (out c i y hc hi hy) (exists_congr fun d =>
    and_congr_right fun hd => and_congr_left fun _ => ?_))
  exact (edges c d).trans (and_iff_right hc |>.trans (and_iff_right hd))

end YesMetaZFC.SetTheory.Descriptive
