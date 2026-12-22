import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCollapse
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # 旧高度上无界的部分图会压小高度

旧层中每个小于 θ 的序数都能单射到 κ。在包含旧层的宏层中，
若有一张从 κ 的子集到 θ 的无界图，给每个 x < θ 选择一个输出超过 x 的 i，
以 i 和该输出内 x 的编号为坐标，得到整段 θ 的单射。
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

set_predicate Ra_local_size_d / ra_local_size_m (κ θ X) in M using (Extensional M) :=
  ⟪∀ ξ ∈ θ, ∃ f ∈ X, Co_inj0_d(ξ,κ,f)⟫

/- 只读取图中实际出现且位于 θ 以下的输出。 -/
set_predicate Ra_unbounded_d / ra_unbounded_m (κ θ g) in M :=
  ⟪∀ x ∈ θ, ∃ i ∈ κ, ∃ ξ ∈ θ, rd_entry0_sat_l(i,ξ,g) ∧ x ∈ ξ⟫

private set_predicate Ra_cf_label_d / ra_cf_label_m (κ θ X g F Q h r x) in M :=
  ⟪∃ i ∈ κ, ∃ ξ ∈ θ, ∃ f ∈ X, ∃ j ∈ κ, rd_entry0_sat_l(i,ξ,g) ∧
    rd_entry0_sat_l(ξ,f,F) ∧ rd_entry0_sat_l(x,j,f) ∧ Ra_label_d(Q,h,i,j,r)⟫

/-- 只需一张层内有界的见证池 X。 -/
theoremₛ ja_cofinal_injection_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
    (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y) (ky : M.mem κ Y) (ty : M.mem θ Y)
    (xy : M.mem X Y) (small : Ra_local_size_d κ θ X)
    (gy : M.mem g Y) (fn : M.IsSetFunction I g) (un : Ra_unbounded_d κ θ g) :
    ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f θ κ := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ co_inj0_m .newest (.bound 2) (.bound 1)
    delta0 := deltaₛ co_inj0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => κ,fun _ => κ⟩
  have sat f ξ : φ.toBinarySchema.denote ρ f ξ ↔ Co_inj0_d ξ κ f := readₛ co_inj0_sat_l Z.1 ..
  obtain_dep ⟨F,fy,fF,row⟩ := ja_uniform_l Z ob ly ty xy φ ρ (fun _ => ky)
    (fun ξ hξ => (small ξ hξ).imp fun f a => ⟨a.1,(sat f ξ).mpr a.2⟩)
  have at' ξ f (e : Rd_entry_d ξ f F) := (co_inj0_iff_l k).mp ((sat f ξ).mp (row ξ f e))
  obtain_dep ⟨Q,h,qy,hy,sq,inj⟩ := ja_square_into_l Z hw ob ly lim ky
  have pair : Ra_pairing_d k κ Q h := ⟨sq,inj⟩
  let ψ : Delta0BinarySchema 7 := {
    code := closedₛ ra_cf_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (ra_label_delta_l ..))))))) }
  let σ : Env M 7 := ⟨fun i => [κ,θ,X,g,F,Q,h].get i,fun _ => κ⟩
  have read r x : ψ.toBinarySchema.denote σ r x ↔ Ra_cf_label_d κ θ X g F Q h r x :=
    readₛ ra_cf_label_sat_l Z.1 ..
  obtain_dep ⟨H,hy',fh,out⟩ := ja_uniform_l Z ob ly ty ky ψ σ
    (Fin.cases ky (Fin.cases ty (Fin.cases xy (Fin.cases gy (Fin.cases fy
      (Fin.cases qy (Fin.cases hy (fun i => i.elim0)))))))) (by
      intro x xt
      obtain_dep ⟨i,ik,ξ,hξ,ig,hx⟩ := un x xt
      obtain_dep ⟨f,fx,ξf⟩ := fF.2.1 ξ hξ
      obtain_dep ⟨j,jk,xj⟩ := (at' ξ f ξf).1.2.2 x hx
      obtain_dep ⟨r,rk,label⟩ := pair.label_l ik jk
      exact ⟨r,rk,(read r x).mpr ⟨i,ik,ξ,hξ,f,fx,j,jk,ig,ξf,xj,label⟩⟩)
  refine ⟨H,hy',fn0_function_l k fh,?_⟩
  intro x y r xr yr
  obtain_dep ⟨i,_,ξ,_,f,_,j,_,ig,ξf,xj,p⟩ := (read r x).mp (out x r xr)
  obtain_dep ⟨i',_,η,_,f',_,j',_,ig',ηf,yj,q⟩ := (read r y).mp (out y r yr)
  obtain ⟨rfl,rfl⟩ := pair.label_inj_l p q
  obtain rfl := fn.2 i ξ η ig ig'
  obtain rfl := (fn0_function_l k fF).1.2 ξ f f' ξf ηf
  exact (at' ξ f ξf).2 x y j xj yj

include Z in
/-- 传递封套截出的序数部，已严格高过同层图中的每个序数值。 -/
theoremₛ ja_graph_bound_l (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (ht : Ra_height_d θ X)
    (gx : M.mem g X) :
    ∃ d, M.mem d θ ∧ ∀ i ξ, Rd_entry_d i ξ g → M.IsOrdinal ξ → M.mem ξ d := by
  obtain_dep ⟨T,tx,tr,gt⟩ := ja_transitive_enclosure_l Z lx gx
  obtain_dep ⟨d,dx,ord⟩ := ja_ordinal_part_l Z oa lx tx
  have od := KP.ordinal_of_transitive_l k (A := d)
    (fun x xd y yx => (ord y).mpr ⟨tr x ((ord x).mp xd).1 y yx,((ord x).mp xd).2.mem yx⟩)
    (fun x xd => ((ord x).mp xd).2)
  exact ⟨d,(ht d).mpr ⟨dx,od⟩,fun _ ξ e o => (ord ξ).mpr ⟨(rd_entry_transitive_l tr gt e).2,o⟩⟩

/-- 尚未增加 κ 子集的层中，任何 κ 上的部分函数在旧高度内的输出都有严格上界。 -/
theoremₛ Ra_power_cut_d.bounded_l (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (lim : M.IsLimitOrdinal θ) (ht : Ra_height_d θ X)
    (kt : M.mem κ θ) (small : Ra_local_size_d κ θ X)
    (s : Ra_power_cut_d A a X κ c U) (gu : M.mem g U) (fn : M.IsSetFunction I g) :
    ∃ b, M.mem b θ ∧ ∀ i ξ, M.mem i κ → M.mem ξ θ → Rd_entry_d i ξ g → M.mem ξ b := by
  have no (un : Ra_unbounded_d κ θ g) : False := by
    rcases KP.ordinal_trichotomy_l k oa s.ordinal with eq | ac | ca
    · subst c
      obtain rfl := ja_value_unique_l K lx s.level
      obtain_dep ⟨d,dt,bound⟩ := ja_graph_bound_l Z oa lx ht gu
      obtain_dep ⟨i,_,ξ,hξ,e,h⟩ := un d dt
      exact KP.mem_irrefl_d k d ((lim.1.mem dt).transitive ξ (bound i ξ e (lim.1.mem hξ)) d h)
    · have xu := ja_value_mem_l K ac lx s.level
      have ku := ja_value_trans_l K s.level X xu κ ((ht κ).mp kt).1
      obtain_dep ⟨δ,du,ord⟩ := ja_ordinal_part_l Z s.ordinal s.level xu
      have tu : M.mem θ U := Z.1.eq_of_same_members δ θ (fun x => (ord x).trans (ht x).symm) ▸ du
      obtain_dep ⟨f,fu,inj⟩ := ja_cofinal_injection_l Z hw lk s.ordinal s.level ku tu xu small gu fn un
      obtain_dep ⟨r,ru,rf,onto,_⟩ := ja_retract_l Z s.ordinal s.level ku tu lim.2.1 fu inj
      exact s.no_collapse_l Z hw oa lx lim ht kt ru rf onto
    · exact KP.mem_irrefl_d k c (s.above c ca)
  apply Classical.byContradiction
  intro bad
  apply no
  intro x xt
  apply Classical.byContradiction
  intro low
  obtain_dep ⟨b,bt,xb⟩ := lim.2.2 x xt
  apply bad
  refine ⟨b,bt,fun i ξ ik ξt e => ?_⟩
  rcases lim.1.compare_eq_l Z.1 ξt xt with eq | lt | gt
  · exact eq.symm ▸ xb
  · exact (lim.1.mem bt).transitive x xb ξ lt
  · exact (low ⟨i,ik,ξ,ξt,e,gt⟩).elim

end YesMetaZFC.SetTheory.InnerModel
