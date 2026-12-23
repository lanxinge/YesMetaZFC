import YesMetaZFC.SetTheory.LargeCardinal.Extender.SourceJointFiber
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportTests

/-! # 相对测度上的共同约束层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f P i x a b r A V n z t H D D' : M.Domain}
variable {F m E B L s T U W m' n' ρ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (base : Ew_source_d k ω d L X F)
    (seq : Fseq_space_d I ω L S) (fa : Fn0_d ω S A) (fb : Fn0_d ω X B)
    (large : ∀ i a E U, Rd_entry_d i a A → Rd_entry_d i E B → Rd_entry_d a U F → M.mem E U)
include Z hw base seq fa fb large

/-- 固定单射支撑 c。对约束数 r 归纳，每步只向下细化一次。
不要求可数列 A、B 在 X 中，也不要求滤子接纳任意外部超集。 -/
theoremₛ Ew_source_d.refine_l (nw : M.mem n ω) (inj : M.IsSetInjectionFromTo I c n L)
    (cv : Rd_entry_d c V F) :
    ∀ r, M.mem r ω → ∃ T, M.mem T V ∧ ∀ s, M.mem s T → Ec_all_d d L A B r c s := by
  haveₛ⟨n',D,_,fc,sp,ultra⟩ := base.measures.measure _ _ cv
  obtain rfl := fc.domain_eq_l Z.1 (fn0_of_function_l k inj.1)
  apply hw.induction (fun r => ∃ T, M.mem T V ∧ ∀ s, M.mem s T → Ec_all_d d L A B r c s)
  · letₛ Y := ⟪r ∈ ω | ∃ T ∈ V, ∀ s ∈ T, Ec_all_d(d,L,A,B,r,c,s)⟫
    exact ⟨Y,hY⟩
  · exact fun z hz => ⟨D,ultra.base.top,fun s _ i _ _ iz => (hz i iz).elim⟩
  intro i iw ih r succ
  haveₛ⟨T,tv,prev⟩ := ih
  haveₛ⟨a,as',ia⟩ := fa.2.1 _ iw
  haveₛ⟨E,ex,ie⟩ := fb.2.1 _ iw
  haveₛ⟨m,mw,am⟩ := (seq a).mp as'
  haveₛ⟨U,au⟩ := base.measures.total _ _ mw (fn0_of_function_l k am)
  have eu := large _ _ _ _ ia ie au
  haveₛ⟨m',D',_,am',sp',measure⟩ := base.measures.measure _ _ au
  obtain rfl := am'.domain_eq_l Z.1 (fn0_of_function_l k am)
  haveₛ⟨P,pv,test⟩ := ec_source_test_l Z base.coherent ex mw nw am' fc inj.2 au cv eu
    (fun t ht => (sp' t).mp (measure.base.bounds _ eu _ ht)) sp ultra.base
  haveₛ⟨W,wv,wt,wp⟩ := ultra.base.meet _ _ tv pv
  refine ⟨W,wv,fun s sw j b R jr jb jr' => ?_⟩
  rcases (succ j).mp jr with ji | eq
  · exact prev _ (wt _ sw) _ _ _ ji jb jr'
  obtain rfl := Z.1.eq_of_same_members j i eq
  obtain rfl := (fn0_function_l k fa).1.2 _ _ _ jb ia
  obtain rfl := (fn0_function_l k fb).1.2 _ _ _ jr' ie
  exact ((test _).mp (wp _ sw)).2

set_predicate Ew_level_d / ew_level_m (d L F A B f n T) in M using (Extensional M) :=
  ⟪∃ c V, Fn0_d(n,L,c) ∧ c ⊆ f ∧ rd_entry0_sat_l(c,V,F) ∧ T ∈ V ∧
    ∀ s ∈ T, Ec_all_d(d,L,A,B,n,c,s)⟫

/-- 在每个前缀处同时处理前 n 项中坐标已齐的测试。
正集逐层属于 X，整张层表仅在外部收集。 -/
theoremₛ Ew_source_d.levels_l (dc : Dc_d I ω) (hf : M.IsSetInjectionFromTo I f ω L) :
    ∃ H, Ef_levels_d ω d H ∧ Es_fiber_d I ω L F H f ∧
      ∀ n T, Rd_entry_d n T H → ∀ s, M.mem s T →
      ∀ c, Fn0_d n L c → M.MemberSubset c f → Ec_all_d d L A B n c s := by
  let φ : BinarySchema 6 := {code := closedₛ set! (T n d L F A B f)
    ⟪⌜ew_level_m⌝ₚ(d,L,F,A,B,f,n,T)⟫}
  let ρ := envₛ[d,L,F,A,B,f]
  have read n T : φ.denote ρ n T ↔ Ew_level_d d L F A B f n T := readₛ ew_level_sat_l Z.1 ..
  haveₛ⟨H,hh,pick⟩ := dc_uniformize_formula_l Z φ ρ hw dc (X := X) (by
    intro n nw
    haveₛ⟨c,fc,cf,_⟩ := ds_prefix_l I Z hw hf.1 nw
    have inj : M.IsSetInjectionFromTo I c n L :=
      ⟨fc,fun i j x ix jx => hf.2 _ _ _ ((cf.2 _ _).mp ix).2 ((cf.2 _ _).mp jx).2⟩
    haveₛ⟨V,cv⟩ := base.measures.total _ _ nw (fn0_of_function_l k fc)
    haveₛ⟨T,tv,all⟩ := base.refine_l Z hw seq fa fb large nw inj cv n nw
    exact ⟨T,base.inside cv tv,(read n T).mpr
      ⟨c,V,fn0_of_function_l k fc,(ds_restrict_iff_l I fc hf.1.1).mp cf,cv,tv,all⟩⟩)
  have row n T (nt : Rd_entry_d n T H) := (read _ _).mp (pick _ _ nt)
  refine ⟨H,⟨⟨X,hh⟩,?_⟩,⟨fn0_of_function_l k hf.1,?_⟩,?_⟩
  · intro n T nt s st
    haveₛ⟨c,_,fc,_,cv,tv,_⟩ := row n T nt
    haveₛ⟨m,D,_,mc,sp,ultra⟩ := base.measures.measure _ _ cv
    exact mc.domain_eq_l Z.1 fc ▸ (sp s).mp (ultra.base.bounds _ tv _ st)
  · intro n nw
    haveₛ⟨T,_,nt⟩ := hh.2.1 n nw
    haveₛ⟨c,V,fc,cf,cv,tv,_⟩ := row n T nt
    exact ⟨T,c,V,nt,fc,cf,cv,tv⟩
  · intro n T nt s st c fc cf
    haveₛ⟨b,_,fb',bf,_,_,all⟩ := row n T nt
    have same := ((ds_restrict_iff_l I (fn0_function_l k fb') hf.1.1).mpr bf).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l k fc) hf.1.1).mpr cf)
    exact same ▸ all _ st

end YesMetaZFC.SetTheory.LargeCardinal
