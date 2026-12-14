import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedMap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMapTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverFirstGap

/-! # 从短编号段的列迹回读任意种子的共同点

允许分两次压缩编号。只对最后一段的下标集合要求原像完整，
不需要 κ 处的幂集相等，也不需要编号表覆盖超幂代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A : M.Domain} {Φ : List Lr_formula}

section
variable (a : Extensional M)
private set_predicate Dj_column_id_d / dj_column_id_m (T e b f c h z i) in M using a :=
  ⟪∃ x ∈ T, ∃ r ∈ b, ∃ s ∈ c, rd_entry0_sat_l(x,r,e) ∧ rd_entry0_sat_l(r,s,f) ∧
    rd_entry0_sat_l(s,i,h) ∧ z ∈ x⟫

private set_predicate Dj_column_witness_d / dj_column_witness_m (T e b f c h D κ) in M using a :=
  ⟪∃ z ∈ κ, ∀ i ∈ D, Dj_column_id_d(T,e,b,f,c,h,z,i)⟫
end

private theoremₛ dj_column_id_delta_l {n} (T e b f c h z i : Term n) :
    (dj_column_id_m T e b f c h z i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))))

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include g hw

/-- 对上层中 K 后继以下的一个序数编号，同时保留编号图的像在 K 中这一事实。 -/
theoremₛ Dj_lift_d.index_chart_l {a b i} {s t : K.Domain}
    (ab : Rd_entry_d a b j) (is' : Rd_entry_d i s.val j)
    (bt : M.mem b t.val) (nt : K.IsHartogsNumber J t s)
    (wt : M.mem b τ) (st : M.mem s.val τ) :
    ∃ f F, Rd_entry_d f F j ∧ Dj_core_d k ω F ∧ M.IsSetInjectionFromTo I f a i := by
  let m := g.toLr_map_d
  let y : K.Domain := ⟨b,t.property.transitive_l Z bt⟩
  obtain_dep ⟨P,V,ap,rank,lim,_,read⟩ := g.slice
  obtain_dep ⟨L,ln⟩ := (nt.2 y (nt.1.mem bt)).mp bt
  have im := dj_core_inner_l Z ω
  have fn := KP.kp_injection_image_l l k Subtype.val im.inj im.full ln
  obtainₛ Q,sq := ⟪b ×ₖ s.val⟫
  have vp := ZF.v_product_mem_l I Z rank lim (ZF.v_ordinal_mem_l I Z rank wt)
    (ZF.v_ordinal_mem_l I Z rank st) sq
  have lp := (read L.val (v_subset_mem_l I rank vp
    (fun p pl => (sq p).mpr ((fn0_of_function_l k fn.1).1 p pl)))).mpr L.property
  obtain_dep ⟨f,fa,inj⟩ := dj_pull_number_l Z hw m ap is' ab ⟨L.val,lp,fn⟩
  obtain_dep ⟨F,ff⟩ := m.value_l (g.subLevel f fa)
  exact ⟨f,F,ff,g.target f F fa ff,inj⟩

/-- 当三张编号表的合成值严格落在首漏点以下时，正列已有共同的原像坐标。 -/
theoremₛ Dj_lift_d.short_column_l {T T' e e' b b' f f' c c' h h' z d v}
    (prior : Dj_prior_d k ω v A) (vk : M.MemberSubset v κ)
    (dv : M.mem d v) (zd : M.mem z δ) (od : M.IsOrdinal δ)
    (tt : Rd_entry_d T T' j) (ct : Dj_core_d k ω T')
    (ee : Rd_entry_d e e' j) (ce : Dj_core_d k ω e')
    (bb : Rd_entry_d b b' j) (cb : Dj_core_d k ω b')
    (ff : Rd_entry_d f f' j) (cf : Dj_core_d k ω f')
    (cc : Rd_entry_d c c' j) (cc' : Dj_core_d k ω c')
    (hh : Rd_entry_d h h' j) (ch : Dj_core_d k ω h')
    (ie : M.IsSetInjective I e) (fi : M.IsSetInjective I f) (hi : M.IsSetInjective I h) :
    ∃ u, M.mem u κ ∧ ∀ x y r s i, M.mem x T → Rd_entry_d x y j → M.mem z y →
      M.mem r b → Rd_entry_d x r e → M.mem s c → Rd_entry_d r s f →
      M.mem i d → Rd_entry_d s i h → M.mem u x := by
  let m := g.toLr_map_d
  have dk := vk _ dv
  have cd := dj_core_ordinal_l Z (ω := ω) d (g.limit.1.mem dk)
  have cz := dj_core_ordinal_l Z (ω := ω) z (od.mem zd)
  let ρ : Env M 7 := ⟨fun i => [T',e',b',f',c',h',z].get i,fun _ => z⟩
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ dj_column_id_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ dj_column_id_delta_l .. }
  obtain_dep ⟨D,core,cut⟩ := cd.sep_l Z hw φ ρ (Fin.cases ct (Fin.cases ce (Fin.cases cb
    (Fin.cases cf (Fin.cases cc' (Fin.cases ch (Fin.cases cz (fun i => i.elim0))))))))
  have spec i : M.mem i D ↔ M.mem i d ∧ Dj_column_id_d T' e' b' f' c' h' z i :=
    (cut i).trans (and_congr_right fun _ => readₛ dj_column_id_sat_l Z.1 ..)
  obtainₛ Q,sq := ⟪d ×ₖ d⟫
  have da := prior d dv Q sq D core (.inl fun i id => ((spec i).mp id).1)
  let ψ : Formula 1 8 := dj_column_witness_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  let ξ (x y a b u v w q : M.Domain) : Env M 8 :=
    ⟨fun i => [x,y,a,b,u,v,w,q].get i,fun _ => x⟩
  have read x y a b u v w q : Formula.satisfies (ξ x y a b u v w q) ψ ↔
      Dj_column_witness_d x y a b u v w q := dj_column_witness_sat_l Z.1 ..
  have sub : M.MemberSubset D d := fun i id => ((spec i).mp id).1
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have dd := map.fixed_subset_l Z hw m.trans tr src dst (g.fixed d dk)
    (fun i id => g.fixed i (g.limit.1.transitive _ dk _ id)) (g.subLevel _ da) sub
  have top : Dj_column_witness_d T' e' b' f' c' h' D δ :=
    ⟨z,zd,fun i id => ((spec i).mp id).2⟩
  have law := m.delta_l Z hw ψ (by simp -implicitDefEqProofs [ψ])
    (.existsMem _ (.forallMem _ (dj_column_id_delta_l ..)))
    (ξ T e b f c h D κ) (ξ T' e' b' f' c' h' D δ)
    (Fin.cases tt (Fin.cases ee (Fin.cases bb (Fin.cases ff
      (Fin.cases cc (Fin.cases hh (Fin.cases dd (Fin.cases g.move (fun i => i.elim0)))))))))
  obtain_dep ⟨u,uk,hit⟩ := (read T e b f c h D κ).mp (law.mpr
    ((read T' e' b' f' c' h' D δ).mpr top))
  refine ⟨u,uk,?_⟩
  intro x y r s i xt xy zy rb xr sc rs id si
  obtain_dep ⟨r',rr⟩ := m.value_l (m.trans b (m.src_l bb) r rb)
  obtain_dep ⟨s',ss⟩ := m.value_l (m.trans c (m.src_l cc) s sc)
  have id' := (spec i).mpr ⟨id,y,(m.mem_l Z hw xy tt).mp xt,r',(m.mem_l Z hw rr bb).mp rb,
    s',(m.mem_l Z hw ss cc).mp sc,(m.entry_l Z hw xy rr ee).mp xr,
    (m.entry_l Z hw rr ss ff).mp rs,(m.entry_l Z hw ss (g.fixed i (g.limit.1.transitive _ dk _ id))
    hh).mp si,zy⟩
  obtain_dep ⟨a,_,v',_,w,_,av,vw,wi,ua⟩ := hit i id'
  have ws := hi w s i wi si
  subst w
  have vr := fi v' r s vw rs
  subst v'
  exact (ie a x r av xr) ▸ ua

end YesMetaZFC.SetTheory.InnerModel
