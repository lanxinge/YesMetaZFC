import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection
import YesMetaZFC.Model.SetTheory.Embedding.OmegaHull

/-! # 可数闭初等壳的传递坍塌

把可数列逐项送入壳，再把整张函数图拉回。用其值域作为量词界，
只需有界初等性就能逐项认回原列。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_delta_map_d.omega_closed_l (hw : M.IsOmega ω) (tn : M.TransitiveSet N)
    (cl : Rd_closed_d N) (map : Ra_delta_map_d k N W σ) (bij : M.IsSetBijectionFromTo I σ N H)
    (wh : M.mem ω H) (lines : ∀ f, M.IsSetFunctionFromTo I f ω H → M.mem f H) :
    M.mem ω N ∧ ∀ f, Fn0_d ω N f → M.mem f N := by
  obtain_dep ⟨v,vn,vw⟩ := bij.2 ω wh
  have hv : Omega0_d v := by
    transferₛ from ((omega0_iff_l K hw).mpr rfl) via map.delta using [vw,omega0_delta_l] reading omega0_sat_l
  obtain rfl := (omega0_iff_l K hw).mp hv
  refine ⟨vn,fun f ff => ?_⟩
  have fs := fn0_of_function_l k bij.1.1
  obtain_dep ⟨g,comp⟩ := cp0_exists_l k ff fs
  obtain_dep ⟨h,hn,hg⟩ := bij.2 g (lines g (fn0_function_l k comp.1))
  obtain_dep ⟨B,bn,ran⟩ := cl.exists_l k .range hn hn hn
  obtain_dep ⟨D,_,bd⟩ := map.inject.1.2.2 B bn
  have out : Rd_fun_d .range g g g D := by
    transferₛ from ran via map.delta using [hg,hg,hg,bd,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
  have gd := comp.1.retarget_l (C := D) (fun i y iy => (out y).mpr ⟨i,iy⟩)
  have fh : Fn0_d v B h := by
    transferₛ from gd via map.delta using [vw,bd,hg,fn0_delta_l] reading fn0_sat_l
  have eq : f = h := by
    apply ff.ext_l Z.1 fh
    intro i iw
    obtain_dep ⟨a,an,ia⟩ := ff.2.1 i iw
    obtain_dep ⟨b,_,ab⟩ := fs.2.1 a an
    have ib := (comp.value_l ff fs ia).mpr ab
    have ii := map.natural_l Z hw tn iw (tn _ vn _ iw)
    refine ⟨a,ia,?_⟩
    transferₛ from ib via map.delta using [ii,ab,hg,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact eq.symm ▸ hn

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ ra_omega_hull_l (hw : M.IsOmega ω) (tw : M.TransitiveSet W)
    (cw : Ra_closed_d B W) (bw : M.MemberSubset B W)
    (lines : ∀ f, Fn0_d ω W f → M.mem f W)
    (wa : M.mem ω A) (aw : M.MemberSubset A W)
    (inf : M.IsInfiniteCardinal I ω ν) (pow : M.IsPowerSetOf P ν)
    (ap : M.CardinalLessOrEqual I A P) :
    ∃ N D σ H, M.TransitiveSet N ∧ Ra_closed_d D N ∧ M.mem ω N ∧
      (∀ f, Fn0_d ω N f → M.mem f N) ∧ Spred_emb_d I ω N D W B σ ∧
      M.IsSetBijectionFromTo I σ N H ∧ M.MemberSubset A H ∧ M.MemberSubset H W ∧
      M.CardinalLessOrEqual I N P := by
  obtain_dep ⟨c,R,model⟩ := spred_exists_l I Z ⟨ω,aw ω wa⟩ bw
  obtain_dep ⟨H,d,S,sub,elem,ah,⟨u,size⟩,closed⟩ := selem_power_hull_l I C hw model.1
    (fun f h => lines f (fn0_of_function_l k h)) aw inf pow ap
  obtain_dep ⟨N,D,F,σ,tn,_,emb,bij,_,_⟩ := spred_selem_collapse_l Z hw tw model sub elem
  have cl := spred_rud_closed_l I Z hw emb tn tw cw
  have map := (spred_s1_of_emb_l I Z hw emb).bounded_l k tn tw
  obtain ⟨wn,all⟩ := map.omega_closed_l Z hw tn cl.1 bij (ah ω wa) closed
  exact ⟨N,D,σ,H,tn,cl,wn,all,emb,bij,ah,sub.subset,ZF.exists_compositionInjection Z I bij.1 size⟩

end YesMetaZFC.SetTheory.InnerModel
