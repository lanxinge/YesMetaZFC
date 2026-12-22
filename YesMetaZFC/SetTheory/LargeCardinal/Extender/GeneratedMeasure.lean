import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedUltrapower

/-! # 从实际超幂读回原测度

在支撑 a 上同时取恒等代表与 x 的常值代表。Łoś 给出的成员真值集恰为 x，
故 a ∈ j(x) 精确判定 x ∈ F_a。对元数不合的测试，测度的定义域界排除成员关系。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω d d' K L F X R Y S c e j α A χ γ y : M.Domain}

set_predicate Eg_hit_d / eg_hit_m (F a x) in M :=
  ⟪∃ U, rd_entry0_sat_l(a,U,F) ∧ x ∈ U⟫

set_predicate Eg_test_d / eg_test_m (j a x) in M :=
  ⟪∃ y, rd_entry0_sat_l(x,y,j) ∧ a ∈ y⟫

set_predicate Eg_arity_d / eg_arity_m (d n x) in M :=
  ⟪∀ s ∈ x, Fn0_d(n,d,s)⟫

set_predicate Eg_trace_d / eg_trace_m (ω d L X j F) in M using (Extensional M) :=
  ⟪∀ n ∈ ω, ∀ a, Co_inj0_d(n,L,a) → ∀ x ∈ X,
    Eg_hit_d(F,a,x) ↔ Eg_arity_d(d,n,x) ∧ Eg_test_d(j,a,x)⟫

variable (src : Ep_source_d I ω d K X R) (mx : Smem_d I c X R) (my : Smem_d I e Y S)
    (ultra : It_ultra_d I ω d L F c e j)
include src mx my ultra

theoremₛ It_ultra_d.trace_l (family : Em_source_d ω d L X F)
    (coh : Ec_source_d I ω d L X F) (atoms : Ea_atoms_d ω d L F) (normal : En_source_d ω d L X F)
    (od : M.IsOrdinal d) (ol : M.IsOrdinal L) : Eg_trace_d ω d L X j F := by
  have ty := ultra.transitive_l Z my.1
  obtain_dep ⟨X₀,R₀,Y₀,S₀,J,O,W,B,p,T,V,q,b,D,H,i,h,
    x,y',sys,lim,model,wc,bij,he,_,const,map,comp⟩ := ultra
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx.1 x.1
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I my.1 y'.1
  have fix := (ep_seed_collapse_l Z src od.transitive ol.transitive family coh atoms normal
    sys lim wc (fn0_of_function_l k bij.1.1)).2
  intro n nw a inj u ux
  have aj := (sys.indices a).mpr ⟨n,nw,inj.1,((co_inj0_iff_l k).mp inj).2⟩
  obtain_dep ⟨P,_,sp⟩ := src.space_l Z nw
  obtain_dep ⟨U,au⟩ := family.total n a nw inj.1
  have measure := family.at_l Z.1 au inj.1 sp
  obtain_dep ⟨v,_,uv⟩ := map.1.1.2.2 u ux
  obtain_dep ⟨g,gs,seed⟩ := ep_value_identity_l C src family coh sys lim model ty my he fix aj nw inj.1 sp
  obtain_dep ⟨f,_,fn,all',val⟩ := ep_value_constant_l Z src family sys lim const comp nw aj inj.1 sp ux uv
  have los := ep_delta_value_l C src family coh sys lim model ty my he aj inj.1 sp au (k := 2)
    (.mem (.bound 0) (.bound 1)) (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
    (.mem ..) (Fin.cases g (fun _ => f)) ⟨Fin.cases a (fun _ => v),fun _ => v⟩
    (Fin.cases seed (fun _ => val))
  constructor
  · rintro ⟨U',au',hu⟩
    obtain rfl := family.function _ _ _ au au'
    have sub := measure.base.bounds u hu
    refine ⟨fun s h => (sp s).mp (sub s h),v,uv,los.mpr ⟨u,ux,hu,sub,?_⟩⟩
    intro s su η read
    have es := ((gs s (η.bound 0)).mp (read 0)).2
    have eu := (fn0_function_l k fn).1.2 s (η.bound 1) u (read 1) (all' s (sub s su))
    change M.mem (η.bound 0) (η.bound 1)
    exact eu.symm ▸ es ▸ su
  · rintro ⟨arity,v',uv',av⟩
    obtain rfl := map.1.1.1.2 u v v' uv uv'
    obtain_dep ⟨A,_,large,sub,holds⟩ := los.mp av
    refine ⟨U,au,measure.upward A u large ux (fun s h => (sp s).mpr (arity s h)) ?_⟩
    intro s sa
    have sd := sub s sa
    exact holds s sa ⟨Fin.cases s (fun _ => u),fun _ => u⟩
      (Fin.cases ((gs s s).mpr ⟨sd,rfl⟩) (fun _ => all' s sd))

end YesMetaZFC.SetTheory.LargeCardinal
