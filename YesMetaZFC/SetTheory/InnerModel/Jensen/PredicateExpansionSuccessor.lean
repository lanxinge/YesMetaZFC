import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateExpansionMaster

/-! # 由原主码和本行真值图定义下一行

取一个包含待查条目与见证参数的传递闭集。第二列逐项核对候选整表，
第一列读取以该表为参数的原始 Σ₁ 矩阵。前一行投射等于整层高度时，
见证的序数界只须是层内序数，因而不需要把层高放入参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (l : M.Models KP) in
private set_predicate Rwc_next_d / rwc_next_m (w V F) in M using l,l.1 :=
  ⟪Formula.satisfies_isTransitive_iff(V) ∧ rd_closed_sat_l(V) ∧
    ∃ a ∈ V, ∃ p ∈ V, ∃ z ∈ V, rd_triple0_sat_l(w,a,p,z) ∧
    ∃ b ∈ V, ∃ q ∈ V, ∃ T ∈ V, ∃ u ∈ V, KP.ord0_sat_l(b) ∧ Se_quad_d(u,p,b,q,T) ∧
    (∀ t ∈ V, t ∈ T ↔ rwc_entry_sat_l[2] (V,F,b,q,t)) ∧ rwc_entry_sat_l[1] (V,F,a,u,z)⟫

private theoremₛ rwc_next_delta_l {d} (w V F : Term d) : (rwc_next_m w V F).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) <| .conj (rd_closed_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (rd_triple0_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (KP.ord0_delta_l ..) <| .conj (se_quad_delta_l ..) <|
    .conj (.forallMem _ (.iff (.mem ..) (rwc_entry_delta_l ..))) (rwc_entry_delta_l ..)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (lb : M.IsLimitOrdinal β)
    (ly : Ja_value_d A β Y) (ht : Ra_height_d θ Y) (dst : Spred_d I e Y E S)
    (ce : Ra_closed_d E Y)
    (zero : Num_d 0 i) (master : Rth_plot_d k ω c Y θ i P) (one : Rnm_tagged_d 1 Y P E)
    (lev : Rth_level_d k ω c Y θ n D θ) (prev : Rth_plot_d k ω c Y θ n Q)
    (two : Rnm_tagged_d 2 Y Q E) (add : M.SuccessorOf m n) (next : Rth_plot_d k ω c Y θ m G)
local_alias "N₀" => smdl_structure_l I (R := S) dst.1.2.1
include hw ot lb ly ht dst ce zero master one lev prev two add next

private theoremₛ rwc_next_iff_l (wy : M.mem w Y) :
    M.mem w G ↔ ∃ V F : N₀.Domain, Ra_cut_d E V.val F.val ∧ Rwc_next_d w V.val F.val := by
  have ty := ja_value_trans_l K ly
  constructor
  · intro wg
    obtain_dep ⟨_,a,p,z,tag,t,tab,zt⟩ := (next w).mp wg
    obtain_dep ⟨T,pos⟩ := rth_positive_exists_l Z hw c Y D θ a p
    have step : Rth_table_d k ω c Y θ m a p T := .inr ⟨n,add.predecessor_mem,D,θ,add,lev,pos⟩
    obtain rfl := tab.unique_l Z hw ot step
    obtain_dep ⟨b,bt,q,qy,L,lly,hit,u,code,yes⟩ := (pos z).mp zt
    obtain ⟨v,pz,av⟩ := tag
    have py := (pz.mem_l M ty (av.mem_l M ty wy).2).1
    have uy := code.closed_l k ce.1 py ((ht b).mp bt).1 qy lly
    obtain_dep ⟨_,V,_,vy,⟨_,od,lv,_⟩,wv,uv⟩ := ja_layer_pair_l Z lb ly ht wy uy
    have tv := ja_value_trans_l K lv
    have cv := (ja_value_closed_l K od lv).1
    have sub := ty V vy
    obtain ⟨aa,vv⟩ := av.mem_l M tv wv
    obtain ⟨pv,zv⟩ := pz.mem_l M tv vv
    obtain ⟨_,bv,qv,llv⟩ := code.mem_l tv uv
    obtain_dep ⟨F,cut⟩ := ra_cut_exists_l k E V
    have old := ((lev.entry_l Z hw ot).mp hit).2.2.2
    obtain_dep ⟨J,mc⟩ := ra_mc_exists_l Z (c := c) (C := Y) (ρ := a) (p := u) hw
    exact ⟨⟨V,vy⟩,⟨F,ce.2 _ vy _ cut⟩,cut,tv,cv,a,aa,p,pv,z,zv,⟨v,pz,av⟩,
      b,bv,q,qv,L,llv,u,uv,ot.mem bt,se_quad_l.mpr code,
      (prev.verify_l Z hw ot two tv cv sub cut bv qv llv lev).mp old,
      (master.local_l Z hw ot one cv sub cut aa uv zv (.inl ⟨zero,mc⟩)).mp ((mc z).mpr yes)⟩
  · rintro ⟨V,F,cut,tv,cv,a,av,p,pv,z,zv,tag,b,bv,q,qv,L,llv,u,uv,ob,code,test,hit⟩
    have sub := ty _ V.property
    have bt := (ht b).mpr ⟨sub _ bv,ob⟩
    have old := (prev.verify_l Z hw ot two tv cv sub cut bv qv llv lev).mpr test
    have row := (lev.entry_l Z hw ot).mpr ⟨bt,sub _ qv,sub _ llv,old⟩
    obtain_dep ⟨J,mc⟩ := ra_mc_exists_l Z (c := c) (C := Y) (ρ := a) (p := u) hw
    have yes := (mc z).mp ((master.local_l Z hw ot one cv sub cut av uv zv (.inl ⟨zero,mc⟩)).mpr hit)
    obtain_dep ⟨T,pos⟩ := rth_positive_exists_l Z hw c Y D θ a p
    exact (next w).mpr ⟨wy,a,p,z,tag,T,.inr ⟨n,add.predecessor_mem,D,θ,add,lev,pos⟩,
      (pos z).mpr ⟨b,bt,q,sub _ qv,L,sub _ llv,row,u,se_quad_l.mp code,yes⟩⟩

theoremₛ Rth_plot_d.successor_l : Rwc_s1_d dst G := by
  let key : Formula 1 3 := rwc_next_m (.bound 2) (.bound 1) .newest
  have dk : key.IsDelta0 := rwc_next_delta_l ..
  have ck : key.FreeClosed := by simp -implicitDefEqProofs [key]
  let matrix := (pr_cut_m (.bound 1) .newest).conj (pr_base_m key)
  have dm : Pr_delta_d matrix := .conj (.cut ..) (.pure dk)
  have cm : matrix.FreeClosed := ⟨pr_cut_closed_l _ _ rfl rfl,pr_base_closed_l _ ck⟩
  refine ⟨_,.existsE (.existsE (.bounded dm)),cm,fun η => ?_⟩
  have ty := ja_value_trans_l K ly
  have row (V F : N₀.Domain) : Formula.satisfies ((η.push V).push F) matrix ↔
      Ra_cut_d E V.val F.val ∧ Rwc_next_d (η.bound 0).val V.val F.val :=
    (Formula.satisfies_conj_iff ..).trans (and_congr (pr_cut_term_sat_l I k dst ty _ (.bound 1) .newest)
      ((pr_base_sat_l I k dst ty _ key dk).trans (rwc_next_sat_l k _ (.bound 2) (.bound 1) .newest)))
  simp only [Formula.satisfies_exists_iff,row]
  exact (rwc_next_iff_l Z hw ot lb ly ht dst ce zero master one lev prev two add next (η.bound 0).property).symm

end YesMetaZFC.SetTheory.InnerModel
