import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNumberedMap

/-! # 前一编号初段在后一临界点内共尾时，长扩张不能下降

用后一个初段的不可数共尾度同时压低每个记录的号码，再取更高的前一初段。
它的统一支撑界仍在后一临界点以下，恰与可数遗漏定理矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ ν H s m G T : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw
variable {t P F V d S : D.Domain} (w : Dj_window_model_d l o t P F V d S)
  (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (num : M.IsSetFunctionFromTo I m F.val δ)
  (right : Dj_numbered_map_d k ω δ F.val m ν H s)
  (wide : Lr_wide_d ω ν) (vd : M.mem ν δ) (vt : M.mem ν t.val)
  (closed : ∀ a, M.mem a ν → ∃ b, M.mem b ν ∧ Dj_point_above_d k ω δ F.val P.val m a b)
include w inf hd num right wide vd vt closed

theoremₛ Dj_numbered_map_d.no_chain_l
    (chain : Dj_long_chain_d k ω ν s δ t.val G T)
    (rows : ∀ i f, Rd_entry_d i f G → M.mem f F.val) : False := by
  obtain_dep ⟨big,v,u,U,rfl,rfl,iv,ru,vu,wu,hu⟩ := right.source_l C hw
  obtain_dep ⟨L,fn⟩ := chain.2.1
  have inside := fn.retarget_l (C := F.val) rows
  obtain_dep ⟨B,h⟩ := w.chain_l C hw iv vt inside
  obtain_dep ⟨p,seq,records⟩ := h.reserve_l C hw w inside ru vu wu hu
  obtain_dep ⟨a,av,early⟩ := right.capture_l Z num wide seq
  obtain_dep ⟨b,bv,κ,kb,c,cb,E,r,ak,left,lower⟩ := closed a av
  have ov := big.limit.1
  obtain_dep ⟨q,emb,kv,fix,rel,hit⟩ := early κ E r left ak (ov.transitive b bv κ kb)
  obtain_dep ⟨small,_,z,X,_,rfl,_,rz,_,wz,hz⟩ := left.source_l C hw
  have capture : Dj_window_hit_d k ω t.val P.val G B q := by
    intro n nw
    obtain_dep ⟨y,_,ny⟩ := seq.2.1 n nw
    obtain_dep ⟨x,xy⟩ := hit n y ny
    exact ⟨y,x,xy,records n y ny⟩
  exact capture.exclude_l C hw w inf hd big.toDj_frame_d right.2.2.2.2.2.1 ov vd chain rows
    rz wz hz small.toDj_frame_d small.limit.1 left.1 lower
    (ov.transitive c (ov.transitive b bv c cb)) emb kv fix rel h

theoremₛ Dj_numbered_map_d.no_descent_l {α} (reg : D.IsRegularCardinal J t)
    (hh : H_d J t F) (at' : M.MemberSubset α t.val) :
    ¬ Dj_long_desc_d k ω ν s δ α := by
  rintro ⟨G,T,⟨tn,fn,rows,step⟩⟩
  have vt' : M.IsOrdinal ν := right.2.1.1
  let v : D.Domain := ⟨ν,dj_core_ordinal_l Z ν vt'⟩
  have wt : D.mem o t := w.height.1.transitive v vt o right.1
  have vf := ZF.h_ordinal_l J W reg.isLimitOrdinal hh (α := v) vt
  have sub : M.MemberSubset t.val F.val := fun i it => ZF.h_ordinal_l J W reg.isLimitOrdinal hh
    (α := ⟨i,t.property.transitive_l Z it⟩) it
  apply right.no_chain_l C hw w inf hd num wide vd vt closed (G := G) (T := T)
    ⟨tn,fn,fun n f nf => ⟨(rows n f nf).1,(rows n f nf).2.mono_target_l at'⟩,step⟩
  intro n f nf
  obtain ⟨cf,ff⟩ := rows n f nf
  exact ZFC.h_function_l (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) reg wt hh vf
    (dj_function_read_l Z hw (a := v) (h := ⟨f,cf⟩)
      (ff.mono_target_l (fun x hx => sub x (at' x hx))))

end YesMetaZFC.SetTheory.InnerModel
