import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorCheck
import YesMetaZFC.Model.SetTheory.Embedding.Reflect

/-! # 实际泛型后继沿成员满图保持 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ x y, N.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
local notation "K" => ZF.modelsKP Z
local notation "L" => ZF.modelsKP W
local notation "I" => kp_pair_l K
local notation "I'" => kp_pair_l L
include ei ef

/-- 后继通过原集合证书运输。相对泛型与商数据用有界真值，两个初等箭头用全程序保持。
    因而可以先运输实际后继，再在辅助扩张中取得所需可数性。 -/
theorem il_succ_image_l {ω c X R κ J H b Y S s : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (src : Smdl_d I c X R) (ext : Extensional (smdl_structure_l I (R := R) src.2.1))
    (succ : Il_succ_d I ω c X R κ J H b Y S s) :
    Il_succ_d I' (e ω) (e c) (e X) (e R) (e κ) (e J) (e H) (e b) (e Y) (e S) (e s) := by
  obtain ⟨q,D,t,A,U,a,F,p,B,T,j,ν,gen,power,dst,bj,next,comp⟩ := succ
  have source' := image_smdl_l e ei ef K L src
  have target' := image_smdl_l e ei ef K L dst
  have mdl : Smdl_d I a B T := power.2.2.2.2.2.2.2.1.code
  have mdl' := image_smdl_l e ei ef K L mdl
  obtain ⟨f,_,onto,_,rel⟩ := image_smdl_iso_l e ei ef K L src
  have ext' : Extensional (smdl_structure_l I' (R := e R) source'.2.1) := by
    refine ⟨fun x y eq => ?_⟩
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    exact congrArg f (ext.eq_of_same_members a b (fun z => (rel z a).trans ((eq (f z)).trans (rel z b).symm)))
  obtain ⟨data,map⟩ := (il_rel_data0_iff_l Z src ext).mpr power
  have map' := image_smap_l e ei ef Z W hw hw' src mdl map
  have next' := image_smap_l e ei ef Z W hw hw' mdl dst next
  let ρ : Env M 6 := ⟨fun i => [X,R,κ,J,q,H].get i,fun _ => X⟩
  have gen' := (il_pos_generic_sat_l W.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5)).mp
    ((delta0_image_l e ei ef (il_pos_generic_delta_l ..) ρ).mp
      ((il_pos_generic_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr gen))
  let σ : Env M 14 := ⟨fun i => [X,R,κ,H,D,t,A,U,a,F,p,B,T,j].get i,fun _ => X⟩
  have data' := (il_rel_data0_sat_l L (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13)).mp
    ((delta0_image_l e ei ef (il_rel_data0_delta_l ..) σ).mp
      ((il_rel_data0_sat_l K σ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
        (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13)).mpr data))
  have power' := (il_rel_data0_iff_l W source' ext').mp ⟨data',map'⟩
  have bj' : N.IsSetBijectionFromTo I' (e ν) (e B) (e Y) := by
    refine ⟨next'.1,fun y hy => ?_⟩
    obtain ⟨y,hy₀,rfl⟩ := (ef Y y).mp hy
    obtain ⟨x,hx,xy⟩ := bj.2 y hy₀
    exact ⟨e x,(image_member_l e ei ef).mpr hx,(image_entry_iff_l e ei ef (KP.exists_pair K) W.1 ..).mp xy⟩
  let τ : Env M 6 := ⟨fun i => [X,B,Y,j,ν,s].get i,fun _ => s⟩
  have fj := fn0_of_function_l K map.1.1
  have fν := fn0_of_function_l K next.1.1
  have comp' := (cp0_sat_l W.1 (image_env_l e τ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    ((delta0_image_l e ei ef (cp0_delta_l ..) τ).mp
      ((cp0_sat_l Z.1 τ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr
        ((il_comp0_iff_l K fj fν).mpr comp)))
  exact ⟨e q,e D,e t,e A,e U,e a,e F,e p,e B,e T,e j,e ν,gen',power',target',bj',next',
    (il_comp0_iff_l L (fn0_of_function_l L map'.1.1) (fn0_of_function_l L next'.1.1)).mp comp'⟩

end YesMetaZFC.SetTheory.Pmax
