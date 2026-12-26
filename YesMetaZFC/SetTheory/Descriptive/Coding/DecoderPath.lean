import YesMetaZFC.SetTheory.Descriptive.Coding.Moschovakis
open scoped YesMetaZFC.Tactic.Slim

/-! # 解码表的内部有限路径

按反向次序列出路径，最后一项是起点。于是展开一步只需去掉或补回末项。
重访同一个码不产生额外解释，所有成功记录都必须最终到达给定终点。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

variable (kp : M.Models KP) in
set_predicate Mc_path_d / mc_path_m (ω B F E c t) in M using kp, kp.1 :=
  ⟪∃ f ∈ F, ∃ z ∈ ω, ∃ n ∈ ω, ∃ m ∈ ω,
      Formula.satisfies_isEmpty_iff(z) ∧ KP.succ0_sat_l(m,n) ∧ Fn0_d(m,B,f) ∧
      Rd_entry_d(z,t,f) ∧ Rd_entry_d(n,c,f) ∧
      (∀ j ∈ m, Formula.satisfies_extensionalEq_iff_eq(j,z) ∨ (∃ i ∈ j, KP.succ0_sat_l(j,i) ∧
        ∃ a ∈ B, ∃ b ∈ B, Rd_entry_d(i,a,f) ∧ Rd_entry_d(j,b,f) ∧ Rd_entry_d(b,a,E)))⟫

theoremₛ mc_path_iff_l {ω B F E c t} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω B F) (hc : M.mem c B) :
    Mc_path_d ω B F E c t ↔ c = t ∨
      ∃ d, M.mem d B ∧ Rd_entry_d c d E ∧ Mc_path_d ω B F E d t := by
  have kp := ZF.modelsKP hZF
  constructor
  · rintro ⟨f,_,z,hz,n,hn,m,hm,zero,succ,fn,zt,nc,step⟩
    have ff := fn0_function_l kp fn
    rcases step n succ.predecessor_mem with eq | ⟨i,hi,si,a,ha,b,_,ia,nb,ba⟩
    · exact Or.inl (ff.1.2 n c t nc (eq.symm ▸ zt))
    have eq := ff.1.2 n b c nb nc
    subst b
    have on := hw.members_areOrdinals kp n hn
    have zn := on.empty_mem_of_nonempty kp ⟨i,hi⟩ zero
    obtain ⟨g,res⟩ := res0_exists_l kp f n B
    have cut := res0_restriction_l kp fn res
    have fg := cut.isSetFunctionFromTo ff (fun v hv => (succ v).mpr (Or.inl hv))
    refine Or.inr ⟨a,ha,ba,g,(space g).mpr ⟨n,hn,fg⟩,z,hz,i,hw.transitive kp n hn i hi,
      n,hn,zero,si,fn0_of_function_l kp fg,(cut.2 z t).mpr ⟨zn,zt⟩,(cut.2 i a).mpr ⟨hi,ia⟩,?_⟩
    intro j hj
    rcases step j ((succ j).mpr (Or.inl hj)) with h | ⟨k,hk,sk,v,hv,u,hu,kv,ju,uv⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,hk,sk,v,hv,u,hu,(cut.2 k v).mpr ⟨on.transitive j hj k hk,kv⟩,
        (cut.2 j u).mpr ⟨hj,ju⟩,uv⟩
  · rintro (rfl | ⟨d,hd,cd,f,_,z,hz,n,hn,m,hm,zero,succ,fn,zt,nd,step⟩)
    · obtain ⟨z,zero,hz⟩ := hw.1.1
      obtain ⟨o,so,ho⟩ := hw.1.2 z hz
      obtainₛ f,ff,graph := ⟪o ↦ c⟫ using I via hc
      have zc : Rd_entry_d z c f := by balance [graph,so.predecessor_mem]
      refine ⟨f,(space f).mpr ⟨o,ho,ff⟩,z,hz,z,hz,o,ho,zero,so,fn0_of_function_l kp ff,zc,zc,?_⟩
      intro j hj
      exact Or.inl (((so j).mp hj).elim (fun h => (zero j h).elim) (hZF.1.eq_of_same_members _ _))
    · have ff := fn0_function_l kp fn
      obtain ⟨l,g,hl,fg,end'⟩ := ZF.fseq_end_exists_l I hZF hw hm ff hc
      have sm : M.SuccessorOf l m := by
        obtain ⟨u,v,h⟩ := end'
        have eu := h.source.2.2.2.eq hZF.1 fg.2.1
        have ev := h.prefix_sequence.2.2.2.eq hZF.1 ff.2.1
        exact eu ▸ ev ▸ h.length_successor
      have keep i x (ix : Rd_entry_d i x f) := (end'.entries_l I hZF.1 ff.2.1 i x).mpr (Or.inl ix)
      refine ⟨g,(space g).mpr ⟨l,hl,fg⟩,z,hz,m,hm,l,hl,zero,sm,fn0_of_function_l kp fg,keep _ _ zt,
        (end'.entries_l I hZF.1 ff.2.1 m c).mpr (Or.inr ⟨rfl,rfl⟩),?_⟩
      intro j hj
      rcases (sm j).mp hj with jm | eq
      · rcases step j jm with h | ⟨k,hk,sk,v,hv,u,hu,kv,ju,uv⟩
        · exact Or.inl h
        · exact Or.inr ⟨k,hk,sk,v,hv,u,hu,keep _ _ kv,keep _ _ ju,uv⟩
      · have e := hZF.1.eq_of_same_members j m eq
        subst j
        exact Or.inr ⟨n,succ.predecessor_mem,succ,d,hd,c,hc,keep _ _ nd,
          (end'.entries_l I hZF.1 ff.2.1 m c).mpr (Or.inr ⟨rfl,rfl⟩),cd⟩

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

variable (kp : M.Models KP) in
set_predicate Mc_accept_d / mc_accept_m (ω B F E Z c i y) in M using kp, kp.1 :=
  ⟪∃ t ∈ B, Mc_path_d(ω,B,F,E,c,t) ∧ Mc_hit_d(Z,t,i,y)⟫

/-- 以一个已给的终止表 Z 和转移图 E 生成解码表 H。 -/
theoremₛ mc_accept_l {ω B F} (hw : M.IsOmega ω) (space : Fseq_space_d I ω B F)
    (γ E Z : M.Domain) :
    ∃ H, ∀ c i y, M.mem c B → M.mem i γ → M.mem y B →
      (Mc_hit_d H c i y ↔ Mc_hit_d Z c i y ∨ ∃ d, M.mem d B ∧ Rd_entry_d c d E ∧ Mc_hit_d H d i y) := by
  have kp := ZF.modelsKP hZF
  letₛ H := ⟪v ∈ (B × (γ × B as Y) as X) | ∃ c ∈ B, ∃ p ∈ Y, KPair_d(v,c,p) ∧
    ∃ i ∈ γ, ∃ y ∈ B, KPair_d(p,i,y) ∧ Mc_accept_d(ω,B,F,E,Z,c,i,y)⟫ using I
  have read c i y (hc : M.mem c B) (hi : M.mem i γ) (hy : M.mem y B) :
      Mc_hit_d H c i y ↔ Mc_accept_d ω B F E Z c i y := by
    constructor
    · rintro ⟨p,pair,v,outer,hv⟩
      obtain ⟨_,c',_,p',_,outer',i',_,y',_,pair',hit⟩ := (hH v).mp hv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M outer outer'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact hit
    · intro hit
      obtain ⟨p,pair⟩ := (I).total i y
      have hp := (hY p).mpr ⟨i,hi,y,hy,pair⟩
      obtain ⟨v,outer⟩ := (I).total c p
      exact ⟨p,pair,v,outer,(hH v).mpr ⟨(hX v).mpr ⟨c,hc,p,hp,outer⟩,c,hc,p,hp,outer,i,hi,y,hy,pair,hit⟩⟩
  refine ⟨H,fun c i y hc hi hy => (read c i y hc hi hy).trans ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,path,out⟩
    rcases (mc_path_iff_l hZF hw space hc).mp path with rfl | ⟨d,hd,cd,path'⟩
    · exact Or.inl out
    · exact Or.inr ⟨d,hd,cd,(read d i y hd hi hy).mpr ⟨t,ht,path',out⟩⟩
  · rintro (out | ⟨d,hd,cd,hit⟩)
    · exact ⟨c,hc,(mc_path_iff_l hZF hw space hc).mpr (Or.inl rfl),out⟩
    · obtain ⟨t,ht,path,out⟩ := (read d i y hd hi hy).mp hit
      exact ⟨t,ht,(mc_path_iff_l hZF hw space hc).mpr (Or.inr ⟨d,hd,cd,path⟩),out⟩

end YesMetaZFC.SetTheory.Descriptive
