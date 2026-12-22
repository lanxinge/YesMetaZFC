import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameComparison

/-! # 相等、隶属的低片段判据

证书列出一个共同支撑、两张位置映射和一张点态真值表。
它按有界公式核验，任意合格证书给出的答案都相同。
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

variable {G U W : M.Domain}
section
variable (o : Bool)

set_predicate Eg_table_d / eg_table_m (V d C m n l r s f g T) in M using o,(Extensional M) :=
  ⟪∃ D ∈ V, Eg_power_d(V,d,m,D) ∧ ∃ E ∈ V, Eg_power_d(V,d,n,E) ∧
    ∃ G ∈ V, Eg_power_d(V,d,l,G) ∧ Eg_truth_d(d,C,m,n,l,D,E,r,s,f,g,G,T)⟫

theoremₛ eg_table_delta_l {z} (V d C m n l r s f g T : Term z) :
    (eg_table_m o V d C m n l r s f g T).IsDelta0 :=
  .existsMem _ (.conj (eg_power_delta_l ..) (.existsMem _ (.conj (eg_power_delta_l ..)
    (.existsMem _ (.conj (eg_power_delta_l ..) (eg_truth_delta_l ..))))))

set_predicate Eg_check_d / eg_check_m (ω V d χ C m a f n b g c T) in M using o,(Extensional M) :=
  ⟪∃ l ∈ ω, Co_inj0_d(l,χ,c) ∧ ∃ r ∈ V, ∃ s ∈ V,
    Fn0_d(m,l,r) ∧ Fn0_d(n,l,s) ∧ Cp0_d(m,l,χ,r,c,a) ∧ Cp0_d(n,l,χ,s,c,b) ∧
      Eg_table_d(V,d,C,m,n,l,r,s,f,g,T)⟫

theoremₛ eg_check_delta_l {z} (ω V d χ C m a f n b g c T : Term z) :
    (eg_check_m o ω V d χ C m a f n b g c T).IsDelta0 :=
  .existsMem _ (.conj (co_inj0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (cp0_delta_l ..)
      (.conj (cp0_delta_l ..) (eg_table_delta_l ..))))))))

end

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V)
    (dv : M.mem d V) (cv : M.mem C V) (left : Eg_name_d ω V d χ C m a f)
    (right : Eg_name_d ω V d χ C n b g)
include Z hw ob lv dv

/-- 固定位置映射后，所有输入都来自低层。 -/
theoremₛ eg_table_exists_l (o : Bool) (mw : M.mem m ω) (nw : M.mem n ω) (lw : M.mem l ω)
    (rv : M.mem r V) (sv : M.mem s V) (fv : M.mem f V) (gv : M.mem g V)
    (cv : M.mem C V) :
    ∃ T, M.mem T V ∧ Eg_table_d o V d C m n l r s f g T := by
  obtain_dep ⟨w,hw',nat⟩ := KPi.exists_omega_l K
  have natural i (h : M.mem i ω) := ja_natural_mem_l Z lv dv ((nat i).mp (hw.eq_l Z.1 hw' ▸ h))
  have power {i} (iw : M.mem i ω) : ∃ D, M.mem D V ∧ Eg_power_d V d i D := by
    obtain_dep ⟨D,Dv,sp⟩ := ja_finite_space_l Z hw ob lv dv iw
    exact ⟨D,Dv,fun u _ => (sp u).trans ⟨fn0_of_function_l k,fn0_function_l k⟩⟩
  obtain_dep ⟨D,Dv,hD⟩ := power mw
  obtain_dep ⟨E,Ev,hE⟩ := power nw
  obtain_dep ⟨G,Gv,hG⟩ := power lw
  obtain_dep ⟨T,tv,truth⟩ := eg_truth_exists_l Z o ob lv dv cv (natural _ mw) (natural _ nw)
    (natural _ lw) Dv Ev rv sv fv gv Gv
  exact ⟨T,tv,D,Dv,hD,E,Ev,hE,G,Gv,hG,truth⟩

include cv left right

theoremₛ eg_check_exists_l (o : Bool) :
    ∃ c T, M.mem T V ∧ Eg_check_d o ω V d χ C m a f n b g c T := by
  obtain_dep ⟨l,c,lw,inj,ac,bc⟩ := eg_joint_l Z hw left.1 right.1 left.2.1.1 right.2.1.1
  obtain_dep ⟨r,fr,ca⟩ := ac.map_l Z left.2.1.1 inj
  obtain_dep ⟨s,fs,cb⟩ := bc.map_l Z right.2.1.1 inj
  obtain_dep ⟨w,hw',nat⟩ := KPi.exists_omega_l K
  have ln : KP.N0_d l := (nat l).mp (hw.eq_l Z.1 hw' ▸ lw)
  have pos {i p} (iw : M.mem i ω) (fn : Fn0_d i l p) := rd_finite_seq_mem_l Z hw
    (ja_value_closed_l K ob lv).1 dv iw (fn0_function_l k (fn.mono_target_l
      (ja_value_trans_l K lv l (ja_natural_mem_l Z lv dv ln))))
  have rv := pos left.1 fr
  have sv := pos right.1 fs
  obtain_dep ⟨T,tv,table⟩ := eg_table_exists_l Z hw ob lv dv o left.1 right.1 lw rv sv
    left.2.2.1 right.2.2.1 cv
  exact ⟨c,T,tv,l,lw,inj,r,rv,s,sv,fr,fs,ca,cb,table⟩


variable (src : Eg_source_d ω d X) (emb : Ra_delta_map_d k X Y j)
    (image : Rd_entry_d d d' j) (vx : M.MemberSubset V X) (cd : M.MemberSubset χ d')
    (trace : Eg_trace_d ω d L X j F) (cl : M.MemberSubset χ L)
    (ax : Ee_value_d j a f x) (by' : Ee_value_d j b g y)
include src emb image vx cd trace cl ax by'

theoremₛ Eg_check_d.read_l {o : Bool} (tv : M.mem T V)
    (check : Eg_check_d o ω V d χ C m a f n b g c T) :
    Eg_hit_d F c T ↔ if o then x = y else M.mem x y := by
  obtain_dep ⟨l,lw,inj,r,_,s,_,fr,fs,ca,cb,D,Dv,hD,E,Ev,hE,G,Gv,hG,truth⟩ := check
  have sp := hD.space_l Z hw ob lv dv left.1 Dv
  have sq := hE.space_l Z hw ob lv dv right.1 Ev
  have sc := hG.space_l Z hw ob lv dv lw Gv
  have wide : Co_inj0_d l L c := (co_inj0_iff_l k).mpr
    ⟨fn0_function_l k (inj.1.mono_target_l cl),((co_inj0_iff_l k).mp inj).2⟩
  have ar : Eg_arity_d d l T := fun u h => (sc u).mp (truth.1 u h)
  obtain_dep ⟨U,_,tu⟩ := emb.inject.1.2.2 T (vx T tv)
  apply (trace l lw c wide T (vx T tv)).trans
  have read := truth.image_l Z hw src emb image left.1 right.1 lw sp sq sc (vx _ cv)
    (left.2.2.2.at_l Z.1 sp) (right.2.2.2.at_l Z.1 sq) (inj.1.mono_target_l cd) fr fs
    (cp0_mono_l cd ca) (cp0_mono_l cd cb) ax by' tu
  exact Iff.trans ⟨fun ⟨_,u,te,ce⟩ => emb.inject.1.1.2 T u U te tu ▸ ce,fun h => ⟨ar,U,tu,h⟩⟩ read

/-- 压低支撑后的判定不再使用 j。可取任意一份合格的共同支撑。 -/
theoremₛ Eg_name_d.compare_l (o : Bool) (piece : Eg_piece_d ω χ F V R) :
    (if o then x = y else M.mem x y) ↔
      ∃ c, ∃ T, M.mem T V ∧ Eg_check_d o ω V d χ C m a f n b g c T ∧ Rd_entry_d c T R := by
  have read {c T} (tv : M.mem T V) (check : Eg_check_d o ω V d χ C m a f n b g c T) :
      Rd_entry_d c T R ↔ if o then x = y else M.mem x y := by
    have ok := check.read_l Z hw ob lv dv cv left right src emb image vx cd trace cl ax by' tv
    obtain_dep ⟨l,lw,inj,_⟩ := check
    exact (piece.entry_l k lw inj tv).trans ok
  constructor
  · intro holds
    obtain_dep ⟨c,T,tv,check⟩ := eg_check_exists_l Z hw ob lv dv cv left right o
    exact ⟨c,T,tv,check,(read tv check).mpr holds⟩
  · rintro ⟨c,T,tv,check,hit⟩
    exact (read tv check).mp hit

end YesMetaZFC.SetTheory.LargeCardinal
