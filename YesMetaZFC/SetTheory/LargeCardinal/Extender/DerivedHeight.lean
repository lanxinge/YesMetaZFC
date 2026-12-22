import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedLowSection

/-! # 作用高度恰为共同后继时的实际长商

取 π 的有界像的并为目标。低层中每个集合有一份可由 d 枚举的传递容器，
因而目标中的每个值都已有单点名字。相反，每个有限支撑值都由函数值域的像包住。
由此直接得到良基的传递商和同一常值图，并同时构造导出测度族。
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
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}

variable (hw : M.IsOmega ω) (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (ht : Ra_height_d b V) (db : M.mem d b) (num : Ra_local_size_d d b V)
    (map : Ra_delta_map_d k V W π) (pass : Ra_fin_map_d k V A W B π)
    (dz : Rd_entry_d d ζ π)
include hw lb lv ht db num map pass dz

theoremₛ eg_derived_height_l :
    ∃ ρ U S F, M.IsLimitOrdinal ρ ∧ Ra_image_union_d π b ρ ∧ InnerModel.Ja_value_d B ρ U ∧
      Ra_height_d ρ U ∧ Ra_image_union_d π V U ∧ Ra_local_size_d ζ ρ U ∧
      Ra_delta_map_d k V U π ∧ Ra_fin_map_d k V A U B π ∧ Ra_cofinal_d U π ∧
      Eg_hull_d ω V π d ζ U ∧ Fseq_space_d I ω ζ S ∧ Es_family_d I π d ζ S F ∧
      Em_source_d ω d ζ V F ∧ Ec_source_d I ω d ζ V F ∧ En_source_d ω d ζ V F ∧
      Eg_trace_d ω d ζ V π F := by
  obtain_dep ⟨ρ,U,lr,sup,lu,low⟩ := map.initial_limit_l Z pass lb.1 lv lb lv (fun _ h => h)
  have height := sup.height_l Z map pass lb lv ht (fun _ h => h) lr lu low
  have local' := sup.local_size_l Z lv ht num map dz low lr.1 lu
  have cover x y (e : Rd_entry_d x y π) := low.image_l Z lv map e
  have fn := (fn0_of_function_l k map.inject.1).retarget_l cover
  have lift : Ra_delta_map_d k V U π := ⟨⟨fn0_function_l k fn,map.inject.2⟩,@map.delta⟩
  have fin : Ra_fin_map_d k V A U B π :=
    ⟨lift.inject,@pass.member,@pass.transitive,@pass.cut,@pass.rud⟩
  have co : Ra_cofinal_d U π := by
    intro x xu
    obtain_dep ⟨T,_,Y,ty,xy⟩ := (low x).mp xu
    exact ⟨T,Y,ty,xy⟩
  have dv := ((ht d).mp db).1
  have tu := ja_value_trans_l K lu
  have src := ja_generated_source_l Z hw lb.1 lv dv
  have small := ja_enumerable_l Z hw lb lv ht db num
  have agree : Ra_agree_d d V V := ⟨dv,fun _ h => h,small,fun _ h _ => h⟩
  obtain_dep ⟨S,F,seq,fam,measure,coherent,normal,trace⟩ :=
    eg_derived_family_l Z hw lb.1 lv agree src.closed map dz
  refine ⟨ρ,U,S,F,lr,sup,lu,height,low,local',lift,fin,co,
    ⟨?_,(ja_value_closed_l K lr.1 lu).1,cover,tu ζ (cover _ _ dz)⟩,seq,fam,measure,coherent,normal,trace⟩
  intro x
  refine ⟨fun xu => ?_,fun rep => rep.mem_l Z hw src lift dz tu⟩
  obtain_dep ⟨T,tv,R,tr,xr⟩ := (low x).mp xu
  obtain_dep ⟨C,h,cv,tc,tC,hv,f,onto⟩ := small T tv
  obtain_dep ⟨E,_,ce⟩ := map.inject.1.2.2 C cv
  have xe := pass.transitive ce tc R ((pass.member tr ce).mp tC) x xr
  obtain_dep ⟨n,a,g,⟨nw,inj,gv,⟨D,sp,fun'⟩⟩,val⟩ := eg_single_names_l Z hw src map dz ce hv f onto xe
  exact ⟨n,nw,a,inj,g,gv,⟨D,sp,fun'.mono_target_l (src.transitive _ cv)⟩,val⟩

end YesMetaZFC.SetTheory.LargeCardinal
