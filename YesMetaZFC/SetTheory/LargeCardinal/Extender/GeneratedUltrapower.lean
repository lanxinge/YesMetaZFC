import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorCardinal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal

/-! # 实际超幂的有限支撑表示

从坍塌的原像回到直极限的代表，再用支撑坐标的求值定理，
得到同一条超幂嵌入 j 上的等式 y = j(f)(a)。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω d d' L F X R Y S c e j : M.Domain}

theoremₛ It_ultra_d.delta_l (mx : Smem_d I c X R) (my : Smem_d I e Y S)
    (ultra : It_ultra_d I ω d L F c e j) (hw : M.IsOmega ω) (tx : M.TransitiveSet X) : Ra_delta_map_d k X Y j := by
  have emb := ultra.elementary_l Z mx.1 my.1
  exact ⟨emb.1,fun {_ φ} hd hc => smap_delta_l I Z hw tx (ultra.transitive_l Z my.1) mx my emb φ hc hd⟩

/-- 支撑表示的值一定落入某个源集合的像。 -/
theoremₛ Eg_hull_d.cofinal_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (image : Rd_entry_d d d' j) (span : Eg_hull_d ω X j d L Y) :
    Ra_cofinal_d Y j := by
  intro y yy
  obtain_dep ⟨n,nw,_,_,rep⟩ := (span.read y).mp yy
  balance via [rep.enclose_l Z hw src emb image nw]

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω d d' K L F X R Y S c e j α A χ γ y : M.Domain}
variable (src : Ep_source_d I ω d K X R) (mx : Smem_d I c X R) (my : Smem_d I e Y S)
    (ultra : It_ultra_d I ω d L F c e j)
include src mx my ultra

theoremₛ It_ultra_d.generated_l (family : Em_source_d ω d L X F)
    (coh : Ec_source_d I ω d L X F) (atoms : Ea_atoms_d ω d L F) (normal : En_source_d ω d L X F)
    (od : M.IsOrdinal d) (ol : M.IsOrdinal L) (yy : M.mem y Y) :
    Eg_span_d ω X j d L y := by
  have ty := ultra.transitive_l Z my.1
  obtain_dep ⟨X₀,R₀,Y₀,S₀,J,O,W,B,p,T,V,q,b,D,H,i,h,
    x,y',sys,lim,model,wc,bij,he,_,const,map,comp⟩ := ultra
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx.1 x.1
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I my.1 y'.1
  obtain_dep ⟨E,ed,ey⟩ := bij.2 y yy
  obtain_dep ⟨n,a,U,f,nw,aj,an,sp,fx,fn,rep⟩ := ep_repr_surjective_l Z family sys lim ed
  obtain_dep ⟨m,_,am,inj⟩ := (sys.indices a).mp aj
  obtain rfl := an.domain_eq_l Z.1 am
  have fix := (ep_seed_collapse_l Z src od.transitive ol.transitive family coh atoms normal
    sys lim wc (fn0_of_function_l k bij.1.1)).2
  obtain_dep ⟨g,_,fg⟩ := map.1.1.2.2 f fx
  exact ⟨n,nw,a,(co_inj0_iff_l k).mpr ⟨fn0_function_l k an,inj⟩,f,fx,⟨U,sp,fn⟩,g,fg,
    ep_value_apply_l C src family coh sys lim model ty my he fix const comp fg ⟨E,rep,ey⟩⟩

/-- 任意源内测度系统的良基超幂恰为原长度的支撑壳。 -/
theoremₛ It_ultra_d.hull_l (family : Em_source_d ω d L X F)
    (coh : Ec_source_d I ω d L X F) (atoms : Ea_atoms_d ω d L F) (normal : En_source_d ω d L X F)
    (ol : M.IsOrdinal L) (crit : Wd_crit_d I X j d d') : Eg_hull_d ω X j d L Y := by
  have ty := ultra.transitive_l Z my.1
  have emb := ultra.delta_l Z mx my src.omega src.transitive
  have base := src.generated_source_l Z
  have ld := ultra.support_l Z src family coh atoms normal crit.ordinal ol mx my crit.image
  obtain_dep ⟨B,h⟩ := eg_hull_l Z src.omega base emb crit ty ld
  have eq : B = Y := Z.1.eq_of_same_members B Y fun z => (h.read z).trans
    ⟨fun p => p.mem_l Z src.omega base emb crit.image ty,
      fun p => ultra.generated_l C src mx my family coh atoms normal crit.ordinal ol p⟩
  exact eq ▸ h

/-- 预扩张子的生成元在 χ 中无界且全都严格小于 χ，则 χ 是实际超幂的基数。 -/
theoremₛ It_ultra_d.generator_cardinal_l (pre : Ex_pre_d I ω d L F) (cl : M.mem χ L)
    (high : Eg_cofinal_d ω X j d χ) (bound : Eg_bound_d ω X j d L χ) : Ra_card_d χ Y := by
  have family := pre.measures.source_l k (fun _ D _ _ => ZF.exists_powerSet Z D) X
  have coh := pre.coherent.source_l I X
  have normal := pre.normal.source_l X
  have emb := ultra.delta_l Z mx my src.omega src.transitive
  obtain_dep ⟨t,_,dt⟩ := emb.inject.1.2.2 d src.cardinal_mem
  have crit := ultra.critical_pre_l Z src pre mx my dt
  have span := ultra.hull_l C src mx my family coh pre.atoms normal pre.length crit
  exact span.cardinal_l Z src.omega (src.generated_source_l Z) emb crit (ultra.transitive_l Z my.1)
    high pre.length cl bound

end YesMetaZFC.SetTheory.LargeCardinal
