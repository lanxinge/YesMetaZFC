import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedMeasure

/-! # 导出扩张子的有界片段

给 T 取包含它的传递集的一份 d 长枚举 h。用 h 和 j(h) 在目标中同时读取
x 与 j(x)，不要求 j 的限制图已在目标内。支撑仅按给定的序数界截断。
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
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W ξ : M.Domain}

set_predicate Eg_piece_d / eg_piece_m (ω χ F T P) in M using (Extensional M) :=
  ⟪∀ p, p ∈ P ↔ ∃ n ∈ ω, ∃ a, Co_inj0_d(n,χ,a) ∧
    ∃ x ∈ T, kpair0_sat_l(p,a,x) ∧ Eg_hit_d(F,a,x)⟫

private set_predicate Eg_lookup_d / eg_lookup_m (d h g E a x) in M :=
  ⟪∃ t ∈ d, ∃ y ∈ E, rd_entry0_sat_l(t,x,h) ∧ rd_entry0_sat_l(t,y,g) ∧ a ∈ y⟫

private set_predicate Eg_section_d / eg_section_m (ω d χ H T h g E p) in M using (Extensional M) :=
  ⟪∃ a ∈ H, ∃ x ∈ T, kpair0_sat_l(p,a,x) ∧ ∃ n ∈ ω, Co_inj0_d(n,χ,a) ∧
    Eg_arity_d(d,n,x) ∧ Eg_lookup_d(d,h,g,E,a,x)⟫

private theoremₛ eg_section_delta_l {m} (ω d χ H T h g E p : Term m) :
    (eg_section_m ω d χ H T h g E p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.conj (co_inj0_delta_l ..)
    (.conj (.forallMem _ (fn0_delta_l ..)) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))))))))

variable (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include emb crit

/-- h 不必单射。只要 h(t)=x，第二张表在同一位置的值就只能是 j(x)。 -/
private theoremₛ eg_lookup_l (fn : Fn0_d d U h) (onto : ∀ x, M.mem x U → ∃ t, Rd_entry_d t x h)
    (hg : Rd_entry_d h g j) (ue : Rd_entry_d U E j) (xx : M.mem x X) (xu : M.mem x U) :
    Eg_lookup_d d h g E a x ↔ Eg_test_d j a x := by
  have lift : Fn0_d d' E g := by
    transferₛ from fn via emb.delta using [crit.image,ue,hg,fn0_delta_l] reading fn0_sat_l
  have read {t y} (td : M.mem t d) (tx : Rd_entry_d t x h) (xy : Rd_entry_d x y j) :
      Rd_entry_d t y g := by
    transferₛ from tx via emb.delta using [crit.fixed t td,xy,hg,rd_entry0_delta_l] reading rd_entry0_sat_l
  constructor
  · rintro ⟨t,td,y,_,tx,ty,ay⟩
    obtain_dep ⟨z,_,xz⟩ := emb.inject.1.2.2 x xx
    exact ⟨z,xz,(fn0_function_l k lift).1.2 t y z ty (read td tx xz) ▸ ay⟩
  · rintro ⟨y,xy,ay⟩
    obtain_dep ⟨t,tx⟩ := onto x xu
    have td := (fn.bound_l tx).1
    have ty := read td tx xy
    exact ⟨t,td,y,(lift.bound_l ty).2,tx,ty,ay⟩

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y)
    (same : Ra_agree_d χ X Y) (zx : M.mem z X) (cl : M.MemberSubset z L) (trace : Eg_trace_d ω d L X j F)
include hw lim lx oy ly same zx cl trace

/-- 测试集和支撑都限制在低段时，整个片段在低段中成集。
    枚举图只需在源中，拿到片段后才用两层的子集一致性。 -/
theoremₛ Eg_trace_d.piece_l (vx : M.MemberSubset V X) (small : Ra_enumerable_d d V)
    (tv : M.mem T V) : ∃ P, M.mem P X ∧ Eg_piece_d ω z F T P := by
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have cx := (ja_value_closed_l K lim.1 lx).1
  have xy := same.sub
  have cy := (ja_value_closed_l K oy ly).1
  have dy := xy d crit.source
  have wy := ty d' (emb.inject.1.output_mem_of_pairMember crit.image) ω
    (KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
      (hw.subset_limitOrdinal k (crit.limit_l Z emb)) crit.ordinal_image.transitive (crit.moves_l Z emb))
  -- 所有有限支撑同属一个更早的 rud 闭层 H。
  obtain_dep ⟨r,rb,H,lh,ch⟩ := (ja_limit_l K lim lx z).mp zx
  have hx := ja_value_mem_l K rb lh lx
  have ha {n a} (nw : M.mem n ω) (inj : Co_inj0_d n z a) : M.mem a H :=
    rd_finite_seq_mem_l Z hw (ja_value_closed_l K (lim.1.mem rb) lh).1 ch nw
      (fn0_function_l k (inj.1.mono_target_l (ja_value_trans_l K lh _ ch)))
  have wide {n a} (inj : Co_inj0_d n z a) : Co_inj0_d n L a := (co_inj0_iff_l k).mpr
    ⟨fn0_function_l k (inj.1.mono_target_l cl),((co_inj0_iff_l k).mp inj).2⟩
  obtain_dep ⟨U,h,uv,tr,tu,hv,fn,onto⟩ := small T tv
  obtain_dep ⟨g,gy,hg⟩ := emb.inject.1.2.2 h (vx h hv)
  obtain_dep ⟨E,ey,ue⟩ := emb.inject.1.2.2 U (vx U uv)
  have read {n a x} (nw : M.mem n ω) (inj : Co_inj0_d n z a) (xt : M.mem x T) :
      Eg_hit_d F a x ↔ Eg_arity_d d n x ∧ Eg_lookup_d d h g E a x := by
    have xx := tx _ (vx T tv) _ xt
    exact (trace n nw a (wide inj) x xx).trans
      (and_congr_right fun _ => (eg_lookup_l Z emb crit fn onto hg ue xx (tr T tu x xt)).symm)
  obtain_dep ⟨Q,qx,prod⟩ := ja_prod_l k cx hx (vx _ tv)
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ eg_section_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ eg_section_delta_l .. }
  let ρ : Env M 8 := ⟨fun i => [ω,d,z,H,T,h,g,E].get i,fun _ => X⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Eg_section_d ω d z H T h g E p :=
    readₛ eg_section_sat_l Z.1 ..
  obtain_dep ⟨P,py,sep⟩ := ja_separation_l Z oy ly (xy _ qx) φ ρ
    (Fin.cases wy (Fin.cases dy (Fin.cases (xy _ zx) (Fin.cases (xy _ hx)
      (Fin.cases (xy _ (vx _ tv)) (Fin.cases (xy _ (vx _ hv)) (Fin.cases gy
        (Fin.cases ey (fun i => i.elim0)))))))))
  refine ⟨P,same.subset_l k cx cy qx py (fun p h => ((sep p).mp h).1),fun p => ?_⟩
  apply (sep p).trans
  constructor
  · rintro ⟨_,hp⟩
    obtain_dep ⟨a,_,x,xt,tag,n,nw,inj,hit⟩ := (sat p).mp hp
    exact ⟨n,nw,a,inj,x,xt,tag,(read nw inj xt).mpr hit⟩
  · rintro ⟨n,nw,a,inj,x,xt,tag,hit⟩
    have ah := ha nw inj
    exact ⟨(prod p).mpr ⟨a,ah,x,xt,tag⟩,(sat p).mpr
      ⟨a,ah,x,xt,tag,n,nw,inj,(read nw inj xt).mp hit⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
