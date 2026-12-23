import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.InternalTable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleChain

/-! # 沿内部临界点列合成共尾多张有限元反射表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R d d' f g P i x r δ A V n z h H D F α : M.Domain}
variable {μ E J T U W G W' ν O m : M.Domain}

variable (k₀ : M.Models KP) in
private set_predicate Itv_until_d / itv_until_m (ω T O G R g A d V n) in M using k₀,k₀.1 :=
  ⟪∃ m ∈ ω, ∃ μ W E, KP.succ0_sat_l(m,n) ∧ rd_entry0_sat_l(m,μ,g) ∧
    Itv_station_d(ω,T,O,G,R,μ,W) ∧ E ∈ W ∧ Ek_reflect_d(ω,A,d,μ,V,W,E)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered
variable (cf : M.IsCofinalOrdinalSequence I g ω δ)
    (links : ∀ ⦃n m d d'⦄, M.SuccessorOf m n → Rd_entry_d n d g → Rd_entry_d m d' g →
      Itv_link_d k ω T O G R P A d d')
include cf links
variable {A₀ X Q β : M.Domain}
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A₀ β X) (acc : Ra_acceptable_d k A₀ β)
include root lim lx acc

/-- 从同一个 d 和 V 出发，按内部自然数归纳。两次选择的中间源相同，
因为它只由临界点第一次被命中的位置决定。 -/
theoremₛ It_tree_d.compose_l :
    ∃ z d V, Rd_entry_d z d g ∧ M.mem d δ ∧ Itv_station_d ω T O G R d V ∧
      ∀ x, M.mem x δ → ∃ m μ W E, Rd_entry_d m μ g ∧ M.mem x μ ∧ M.mem μ δ ∧
        Itv_station_d ω T O G R μ W ∧ M.mem E W ∧ Ek_reflect_d ω A d μ V W E := by
  have hw := tree.omega
  have dom := cf.2.1.1.1.2.2
  haveₛ⟨z,empty,zw⟩ := hw.1.1
  haveₛ⟨d,zd⟩ := (dom _).mp zw
  haveₛ⟨o,zo,ow⟩ := hw.1.2 _ zw
  haveₛ⟨e,oe⟩ := (dom _).mp ow
  haveₛ⟨V,U,h,sv,su,first⟩ := (links zo zd oe).sources_l CM tree models sel ordered
  haveₛ⟨F,fu,base⟩ := first.table_l CM tree models root lim lx acc
  have all : ∀ n, M.mem n ω → Itv_until_d ω T O G R g A d V n := by
    apply hw.induction (Itv_until_d ω T O G R g A d V)
    · obtainₛ D,read := ⟪n ∈ ω | Itv_until_d(ω,T,O,G,R,g,A,d,V,n)⟫
      exact ⟨D,read⟩
    · intro n zero
      obtain rfl := num_unique_l Z.1 (show Num_d 0 z from empty) zero
      exact ⟨o,ow,e,U,F,zo,oe,su,fu,base⟩
    intro n _ ih m nm
    haveₛ⟨r,rw,μ,W,E,nr,rm,sw,ew,old⟩ := ih
    obtain rfl := Structure.SuccessorOf.eq Z.1 nm nr
    haveₛ⟨l,ml,lw⟩ := hw.1.2 _ rw
    haveₛ⟨ν,lv⟩ := (dom _).mp lw
    haveₛ⟨W',Y,f,sw',sy,adj⟩ := (links ml rm lv).sources_l CM tree models sel ordered
    obtain rfl := sw.unique_l Z tree sw'
    haveₛ⟨J,jy,comp⟩ := adj.extend_l CM tree models root lim lx acc sw ew old
    exact ⟨l,lw,ν,Y,J,ml,lv,sy,jy,comp⟩
  refine ⟨z,d,V,zd,cf.2.2.2 z zw d zd,sv,?_⟩
  intro x xd
  haveₛ⟨D,range,join⟩ := cf.2.2.1.2.2
  haveₛ⟨r,rd,xr⟩ := (join _).mp xd
  haveₛ⟨n,nr⟩ := (range _).mp rd
  have nw := (dom _).mpr ⟨r,nr⟩
  haveₛ⟨m,mw,μ,W,E,nm,mm,sw,ew,table⟩ := all n nw
  have mu := cf.2.2.2 m mw μ mm
  have rm := cf.2.1.2 _ nw _ mw nm.predecessor_mem _ _ nr mm
  exact ⟨m,μ,W,E,mm,(cf.1.1.mem mu).transitive _ rm _ xr,mu,sw,ew,table⟩

end YesMetaZFC.SetTheory.LargeCardinal
