import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftLift

/-! # 移位在有限支撑代表上的逐坐标作用
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω δ Y W B N i j f g : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
namespace Dj_seed_shift_d
variable (m : Dj_seed_shift_d k δ Y W B N f g) (st : Dj_stage_d δ Y W)
  (wy : M.MemberSubset W Y)
include m st wy

theoremₛ base_l : Dj_base_d k δ Y W δ Y W g := by
  obtain_dep ⟨c,R,src⟩ := spred_exists_l I Z ⟨δ,st.index⟩ wy
  obtain_dep ⟨_,_,ly⟩ := st.level
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) ly
  exact ⟨st.level,ty,⟨c,R,c,R,src,src,((ra_fin_map_iff_l k).mp m.1).s0_l Z st.level (st.level.closed_l (ZF.models_kpi_l Z)) ty src src⟩,m.2.1⟩

theoremₛ apply_l {x y r u v t} (xy : Rd_entry_d x y g) (ru : Rd_entry_d r u g)
    (vt : Rd_entry_d v t g) (xr : Rd_entry_d x r v) : Rd_entry_d y u t := by
  have base := m.base_l Z st wy
  obtain_dep ⟨_,_,_,_,src,dst,map⟩ := base.graph
  exact (map.entry_l k src dst base.trans base.trans xy ru vt).mp xr

variable (hw : M.IsOmega ω) (wb : M.MemberSubset ω B) (fn : Fn0_d δ δ N)
  (s : Ot_shift_d I δ i j f)
include hw wb fn s

theoremₛ tuple_l {n r t u v} (nw : M.mem n ω) (fr : Fn0_d n δ r)
    (rt : Cp0_d n δ δ r f t) (ru : Cp0_d n δ δ r N u) (tv : Cp0_d n δ δ t N v) :
    Rd_entry_d u v g := by
  have nn := m.2.2.1 n (wb n nw)
  have map := (m.base_l Z st wy).inject_l Z
  obtain_dep ⟨w,_,uw⟩ := map.1.2.2 u (st.tuple_mem_l Z hw nw ru.1)
  let ρ (x : M.Domain) : Env M 3 := ⟨Fin.cases n (Fin.cases δ (fun _ => x)), fun _ => x⟩
  let φ := fn0_m (.newest : Term 3) (.bound 1) (.bound 2)
  have read x : Formula.satisfies (ρ x) φ ↔ Fn0_d n δ x := fn0_sat_l Z.1 ..
  have fw := (read w).mp (((m.base_l Z st wy).delta_l Z (p := φ) (fn0_delta_l ..)
    (fn0_m_freeClosed _ _ _ rfl rfl rfl) (ρ u) (ρ w) (Fin.cases nn (Fin.cases m.2.1 (fun _ => uw)))).mp
    ((read u).mpr ru.1))
  suffices w = v from this ▸ uw
  apply fw.ext_l Z.1 tv.1
  intro l ln
  have ll := m.2.2.1 l (wb l (hw.transitive k n nw l ln))
  obtain_dep ⟨x,xd,lx⟩ := fr.2.1 l ln
  obtain_dep ⟨y,yd,xy⟩ := (s.map_l I).2.2 x xd
  obtain_dep ⟨a,_,xa⟩ := fn.2.1 x xd
  obtain_dep ⟨b,_,yb⟩ := fn.2.1 y yd
  have ly := (rt.value_l fr (fn0_of_function_l k (s.map_l I)) lx).mpr xy
  have ab := m.2.2.2 x y a b xy xa yb
  exact ⟨b, m.apply_l Z st wy ll ab uw ((ru.value_l fr fn lx).mpr xa), (tv.value_l rt.1 fn ly).mpr yb⟩

theoremₛ action_l {S} (code : ∀ x p, Rd_entry_d x p S ↔ Fs_term_d Z ω δ Y N B x p) :
    Fs_action_d k δ Y S i j f g := by
  apply fs_term_action_l Z st.ordinal s (fn0_of_function_l k ((m.base_l Z st wy).inject_l Z).1) fn code
  intro n r t u v P F x y nw fb graph fr rt ru tv ux vy
  have uv := m.tuple_l Z st wy hw wb fn s nw fr rt ru tv
  have ff := m.2.2.1 F fb
  obtain_dep ⟨z,_,xz⟩ := ((m.base_l Z st wy).inject_l Z).1.2.2 x (graph.bound_l ux).2
  exact (fn0_function_l k graph).1.2 _ _ _ (m.apply_l Z st wy uv xz ff ux) vy ▸ xz

end Dj_seed_shift_d

end YesMetaZFC.SetTheory.InnerModel
