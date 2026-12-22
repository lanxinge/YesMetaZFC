import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameDomain

/-! # 在层内核验共同支撑证书

把原子判定所需的有限信息装入十个量词。第一项是实际要问的谓词位置，
其余项只作有界集合运算。整个判据不以层高为参数。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {ξ W : M.Domain}
section
variable (o : Bool) (l₀ : M.Models KP)

set_predicate Eg_match_d / eg_match_m (ω V d C p t u ξ c T m a f n b g) in M using o,l₀,l₀.1 :=
  ⟪KP.ord0_sat_l(ξ) ∧ kpair0_sat_l(u,c,T) ∧ T ∈ V ∧
    rd_triple0_sat_l(p,m,a,f) ∧ rd_triple0_sat_l(t,n,b,g) ∧ Eg_check_d(ω,V,d,ξ,C,m,a,f,n,b,g,c,T)⟫

theoremₛ eg_match_delta_l {z} (ω V d C p t u ξ c T m a f n b g : Term z) :
    (eg_match_m o ω V d C p t u ξ c T m a f n b g).IsDelta0 :=
  .conj (KP.ord0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (.mem ..)
    (.conj (rd_triple0_delta_l ..) (.conj (rd_triple0_delta_l ..) (eg_check_delta_l ..)))))

end

include Z in
theoremₛ Eg_check_d.shrink_l {o : Bool} (hw : M.IsOmega ω) (lc : M.IsLimitOrdinal χ)
    (check : Eg_check_d o ω V d χ C m a f n b g c T) :
    ∃ ξ, M.mem ξ χ ∧ Eg_check_d o ω V d ξ C m a f n b g c T := by
  obtain_dep ⟨l,lw,inj,r,rv,s,sv,fr,fs,ca,cb,data⟩ := check
  obtain_dep ⟨ξ,ic,small⟩ := eg_support_bound_l Z hw lc lw inj
  exact ⟨ξ,ic,l,lw,small,r,rv,s,sv,fr,fs,ca.retarget_l small.1,cb.retarget_l small.1,data⟩

theoremₛ Eg_check_d.mono_l {o : Bool} (l₀ : M.Models KP) (sub : M.MemberSubset ξ χ)
    (check : Eg_check_d o ω V d ξ C m a f n b g c T) :
    Eg_check_d o ω V d χ C m a f n b g c T := by
  obtain_dep ⟨l,lw,inj,r,rv,s,sv,fr,fs,ca,cb,data⟩ := check
  exact ⟨l,lw,eg_support_mono_l l₀ inj sub,r,rv,s,sv,fr,fs,cp0_mono_l sub ca,cp0_mono_l sub cb,data⟩

variable (hw : M.IsOmega ω) (ht : Ra_height_d χ W) (cw : Rd_closed_d W)
    (lc : M.IsLimitOrdinal χ) (ww : M.mem ω W) (vw : M.mem V W) (tw : M.TransitiveSet W)
    (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V) (dv : M.mem d V) (cv : M.mem C V)
    (src : Eg_source_d ω d X) (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (vx : M.MemberSubset V X) (cd : M.MemberSubset χ d')
    (trace : Eg_trace_d ω d L X j F) (cl : M.MemberSubset χ L) (piece : Eg_piece_d ω χ F V R)
include hw ht cw lc ww vw tw ob lv dv cv src emb crit vx cd trace cl piece

theoremₛ Eg_denote_d.match_iff_l (o : Bool)
    (left : Eg_denote_d ω V j d χ C p x) (right : Eg_denote_d ω V j d χ C t y) :
    (if o then x = y else M.mem x y) ↔ ∃ v : Fin 10 → {a // M.mem a W},
      M.mem (v 0).val R ∧ Eg_match_d o ω V d C p t (v 0).val (v 1).val (v 2).val (v 3).val
        (v 4).val (v 5).val (v 6).val (v 7).val (v 8).val (v 9).val := by
  obtain_dep ⟨m,a,f,tag,fst,ax⟩ := left
  obtain_dep ⟨n,b,g,tag',snd,by'⟩ := right
  apply (fst.compare_l Z hw ob lv dv cv snd src emb crit.image vx cd trace cl ax by' o piece).trans
  constructor
  · rintro ⟨c,T,tv,check,u,pair,ur⟩
    obtain_dep ⟨ξ,ic,small⟩ := check.shrink_l Z hw lc
    have wc := hw.subset_limitOrdinal k lc
    have aw := eg_support_mem_l Z hw ht cw fst.1 fst.2.1 wc
    have bw := eg_support_mem_l Z hw ht cw snd.1 snd.2.1 wc
    obtain_dep ⟨l,lw,inj,_⟩ := check
    have cm := eg_support_mem_l Z hw ht cw lw inj wc
    have tm := tw _ vw _ tv
    have uw := cw .opair c T c cm tm cm u (rd_opair_value_l Z.1 pair)
    let v : Fin 10 → {a // M.mem a W} := fun i =>
      [⟨u,uw⟩,⟨ξ,((ht ξ).mp ic).1⟩,⟨c,cm⟩,⟨T,tm⟩,⟨m,tw _ ww _ fst.1⟩,⟨a,aw⟩,
        ⟨f,tw _ vw _ fst.2.2.1⟩,⟨n,tw _ ww _ snd.1⟩,⟨b,bw⟩,⟨g,tw _ vw _ snd.2.2.1⟩].get i
    exact ⟨v,ur,lc.1.mem ic,pair,tv,tag,tag',small⟩
  · rintro ⟨v,ur,oi,pair,tv,h,h',small⟩
    have ic := (ht _).mpr ⟨(v 1).property,oi⟩
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l h
    obtain ⟨rfl,rfl,rfl⟩ := tag'.unique_l h'
    exact ⟨_,_,tv,small.mono_l k (lc.1.transitive _ ic),_,pair,ur⟩

end YesMetaZFC.SetTheory.LargeCardinal
