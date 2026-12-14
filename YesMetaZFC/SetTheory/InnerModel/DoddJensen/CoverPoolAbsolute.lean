import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPoolPart

/-! # 一段短鼠支撑的构造与遗传区域对内模型绝对

下降方向按真实最小遗漏鼠切开前段；只要求给定的整段在内模型里，
不要求内模型算出的所有鼠模型与背景相同。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {e : N.Domain → M.Domain}
  (h : Im_d e) (W : N.Models ZF) (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "l" => ZF.modelsKP W
local_alias "L" => ZF.models_kpi_l W
variable {o a S : N.Domain} (ho : N.IsOmega o) (hw : M.IsOmega (e o))
  (oa : M.IsOrdinal (e a)) (fs : Dj_front_d k (e o) (e a) (e S))
include h ho hw oa fs

theoremₛ Im_d.pool_up_l {x} (b : Dj_built_d l o a S x) :
    Dj_built_d k (e o) (e a) (e S) (e x) := by
  obtain_dep ⟨i,ia,q,qa,A,T,Y,f,sub,tc,lv,xy⟩ := b
  refine ⟨e i,h.mem_l.mpr ia,e q,h.mem_l.mpr qa,e A,e T,e Y,?_,
    KP.kp_sub_image_l e h.full sub,tc.image_l L K e h.inj h.full,
    Relative.ja_value_image_l e h.inj h.full lv,h.mem_l.mpr xy⟩
  intro t ta
  obtain_dep ⟨r,ra,rfl⟩ := (h.full A t).mp ta
  obtain ⟨sr,prior⟩ := f r ra
  refine ⟨(h.dj_short_l W Z ho hw).mp sr,fun u su lt => ?_⟩
  have us := (fs _ (h.mem_l.mpr (sub r ra))).2 u
    (su.mono_l (oa.transitive (e i) (h.mem_l.mpr ia))) lt
  obtain_dep ⟨s,rfl⟩ := h.under_l us
  have ss := (h.dj_short_l W Z ho hw).mpr su
  exact h.mem_l.mpr (prior s ss ((h.dj_lt_l W Z C ho hw ss.mouse_l sr.mouse_l).mpr lt))

omit oa in
theoremₛ Im_d.pool_down_l {y} (b : Dj_built_d k (e o) (e a) (e S) y) :
    ∃ x, e x = y ∧ Dj_built_d l o a S x := by
  obtain_dep ⟨i,ia,q,qa,A,T,Y,f,sub,tc,lv,xy⟩ := b
  obtain_dep ⟨r,rfl⟩ := h.under_l ia
  obtain_dep ⟨d,rfl⟩ := h.under_l qa
  obtain_dep ⟨t,ts,cut⟩ := f.index_l C hw sub fun u us => (fs _ us).1.mouse_l
  have index : ∃ p, e p = t ∧ (N.mem p S ∨ p = S) := by
    rcases ts with ts | rfl
    · obtain_dep ⟨p,rfl⟩ := h.under_l ts
      exact ⟨p,rfl,.inl (h.mem_l.mp ts)⟩
    · exact ⟨S,rfl,.inr rfl⟩
  obtain_dep ⟨p,rfl,ps⟩ := index
  have fam (s) (ss : N.mem s S) : Dj_mouse_code_d l o s :=
    (h.dj_mouse_l W Z ho hw).mpr (fs _ (h.mem_l.mpr ss)).1.mouse_l
  obtain_dep ⟨A',rfl⟩ := h.dj_cut_l W C ho hw ps fam cut
  have f' : Dj_front_d l o r A' := by
    intro s sa
    obtain ⟨sr,prior⟩ := f _ (h.mem_l.mpr sa)
    have s' := (h.dj_short_l W Z ho hw).mpr sr
    exact ⟨s',fun u su lt => h.mem_l.mp (prior _ ((h.dj_short_l W Z ho hw).mp su)
      ((h.dj_lt_l W Z C ho hw su.mouse_l s'.mouse_l).mp lt))⟩
  obtain_dep ⟨T',tc'⟩ := ZF.tc_exists_l (kp_pair_l l) W A'
  obtain rfl := tc_unique_l Z.1 (tc'.image_l L K e h.inj h.full) tc
  obtain_dep ⟨Y',lv'⟩ := Relative.ja_value_exists_l T' L d
  obtain rfl := Relative.ja_value_unique_l (e T') K (Relative.ja_value_image_l e h.inj h.full lv') lv
  obtain_dep ⟨x,rfl⟩ := h.under_l xy
  exact ⟨x,rfl,r,h.mem_l.mp ia,d,h.mem_l.mp qa,A',T',Y',f',
    fun s sa => h.mem_l.mp (sub (e s) (h.mem_l.mpr sa)),tc',lv',h.mem_l.mp xy⟩

theoremₛ Im_d.pool_part_l {x} :
    Dj_pool_part_d l o a S x ↔ Dj_pool_part_d k (e o) (e a) (e S) (e x) := by
  constructor
  · rintro ⟨T,f,i,ia,ht,hf,tr,xt,num⟩
    exact ⟨e T,e f,e i,h.mem_l.mpr ia,h.pool_up_l W C ho hw oa fs ht,h.pool_up_l W C ho hw oa fs hf,
      image_transitive_l e h.full tr,h.mem_l.mpr xt,
      (co_inj0_iff_l k).mpr (KP.kp_injection_image_l l k e h.inj h.full ((co_inj0_iff_l l).mp num))⟩
  · rintro ⟨T,f,i,ia,ht,hf,tr,xt,num⟩
    obtain_dep ⟨T',rfl,t'⟩ := h.pool_down_l W C ho hw fs ht
    obtain_dep ⟨f',rfl,f'₀⟩ := h.pool_down_l W C ho hw fs hf
    obtain_dep ⟨i',rfl⟩ := h.under_l ia
    let ρ : Env N 3 := ⟨Fin.cases T' (Fin.cases i' (fun _ => f')),fun _ => T'⟩
    have eq := delta0_image_l e h.inj h.full
      (φ := co_inj0_m (.newest : Term 3) (.bound 1) (.bound 2)) (co_inj0_delta_l ..) ρ
    exact ⟨T',f',i',h.mem_l.mp ia,t',f'₀,
      fun r hr z hz => h.mem_l.mp (tr (e r) (h.mem_l.mpr hr) (e z) (h.mem_l.mpr hz)),
      h.mem_l.mp xt,(co_inj0_sat_l W.1 ρ .newest (.bound 1) (.bound 2)).mp
        (eq.mpr ((co_inj0_sat_l Z.1 (image_env_l e ρ) .newest (.bound 1) (.bound 2)).mpr num))⟩

end YesMetaZFC.SetTheory.InnerModel
