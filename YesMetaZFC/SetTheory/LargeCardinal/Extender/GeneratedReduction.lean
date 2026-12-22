import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedHull

/-! # 去掉生成元上界以外的坐标

若 χ 以上直到 λ 没有生成元，取最小的尚未进入 χ 支撑壳的序数。
它的每个较小坐标已在壳中，从而它自己的求值也在壳中。
最后把函数值域缩到所给旧集合，保留支撑处的值。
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

private set_predicate Eg_preserve_d / eg_preserve_m (f C x y) in M :=
  ⟪∀ z ∈ C, rd_entry0_sat_l(x,z,f) → Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

private set_predicate Eg_agree_d / eg_agree_m (D C f g) in M :=
  ⟪∀ x ∈ D, ∀ z ∈ C, rd_entry0_sat_l(x,z,f) → rd_entry0_sat_l(x,z,g)⟫

private theoremₛ eg_agree_delta_l {l} (D C f g : Term l) : (eg_agree_m D C f g).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include hw src emb crit

theoremₛ Eg_hull_d.generators_l (h : Eg_hull_d ω X j d χ B) (ol : M.IsOrdinal L)
    (high : ∀ γ, M.mem γ L → Eg_generator_d ω X j d γ → M.mem γ χ) : M.MemberSubset L B := by
  have low := src.transitive d crit.source
  obtainₛ T,cut := ⟪γ ∈ L | γ ∉ B⟫
  intro x xl
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨γ,gt,least⟩ := KP.mem_minimal_exists_d k ⟨x,(cut x).mpr ⟨xl,bad⟩⟩
  obtain ⟨gl,out⟩ := (cut γ).mp gt
  have sub : M.MemberSubset γ B := fun z zg => Classical.byContradiction fun miss =>
    least z ((cut z).mpr ⟨ol.transitive γ gl z zg,miss⟩) zg
  apply out
  apply h.low
  apply high γ gl
  rintro ⟨n,nw,q,inj,f,fx,⟨D,space,fn⟩,val⟩
  exact out (h.apply_l Z hw src emb crit nw (inj.1.mono_target_l sub)
    ⟨f,fx,⟨D,space,fn.mono_target_l low⟩,val⟩)

theoremₛ Eg_span_d.reduce_l (ty : M.TransitiveSet Y) (cd : M.MemberSubset χ d')
    (ol : M.IsOrdinal L) (high : ∀ γ, M.mem γ L → Eg_generator_d ω X j d γ → M.mem γ χ)
    (rep : Eg_span_d ω X j d L y) : Eg_span_d ω X j d χ y := by
  obtain_dep ⟨B,h⟩ := eg_hull_l Z hw src emb crit ty cd
  obtain_dep ⟨n,nw,q,inj,val⟩ := rep
  exact (h.read y).mp (fillₛ h.apply_l via [inj.1.mono_target_l (h.generators_l Z hw src emb crit ol high)])

omit hw emb crit in
include Z in
/-- 只在取值越出 C 时才改值，所得代表函数仍在源内。 -/
theoremₛ Eg_source_d.retarget_l (nw : M.mem n ω) (sp : Ep_space_d d n D)
    (cx : M.mem C X) (ne : ∃ z, M.mem z C) (fx : M.mem f X) (fn₀ : Fn0_d D X f) :
    ∃ g, M.mem g X ∧ Fn0_d D C g ∧
      ∀ x, M.mem x D → ∀ z, M.mem z C → Rd_entry_d x z f → Rd_entry_d x z g := by
  have fn := fn0_function_l k fn₀
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ eg_preserve_m (.bound 2) (.bound 3) .newest (.bound 1)
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let e : Env M 2 := ⟨Fin.cases f (fun _ => C),fun _ => X⟩
  have sat v x : φ.toBinarySchema.denote e v x ↔ Eg_preserve_d f C x v := readₛ eg_preserve_sat_l Z.1 ..
  obtain_dep ⟨g,gx,hg,read⟩ := src.uniform_l Z nw sp cx φ e (Fin.cases fx (fun _ => cx)) (by
    intro x xd
    obtain_dep ⟨u,_,xu⟩ := fn.2.2 x xd
    by_cases uc : M.mem u C
    · exact ⟨u,uc,(sat u x).mpr fun v _ xv => fn.1.2 _ _ _ xu xv⟩
    · obtain_dep ⟨z,zc⟩ := ne
      exact ⟨z,zc,(sat z x).mpr fun v vc xv => (uc ((fn.1.2 _ _ _ xv xu) ▸ vc)).elim⟩)
  refine ⟨g,gx,hg,?_⟩
  intro x xd v vc xv
  obtain_dep ⟨u,_,xu⟩ := hg.2.1 x xd
  exact ((sat u x).mp (read x u xu) v vc xv) ▸ xu

omit crit in
/-- 若 y ∈ j(C)，则代表函数可改成 C 值。 -/
theoremₛ Eg_at_d.restrict_l (image : Rd_entry_d d d' j) (nw : M.mem n ω) (seed : Fn0_d n d' q)
    (cc : Rd_entry_d C c' j) (yc : M.mem y c') (rep : Eg_at_d X j d n q y) :
    ∃ g, M.mem g X ∧ Ep_fun_d d C n g ∧ Ee_value_d j q g y := by
  have cx := emb.inject.1.input_mem_of_pairMember cc
  have ne : ∃ z, M.mem z C := by
    apply Classical.byContradiction
    intro empty
    have zero : Num_d 0 C := fun z h => empty ⟨z,h⟩
    have bad : Num_d 0 c' := by
      transferₛ from zero via emb.delta using [cc,num0_delta_l,num0_closed_l 0 (.bound 0 : Term 1) rfl] reading num0_sat_l
    exact bad y yc
  obtain_dep ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw emb image nw
  obtain_dep ⟨f,fx,fun',f',ff,qy⟩ := rep
  obtain_dep ⟨g,gx,hg,law⟩ := src.retarget_l Z nw sp cx ne fx (fun'.at_l Z.1 sp)
  obtain_dep ⟨g',_,gg⟩ := emb.inject.1.2.2 g gx
  have lift : Eg_agree_d D' c' f' g' := by
    transferₛ from law via emb.delta using [dd,cc,ff,gg,eg_agree_delta_l] reading eg_agree_sat_l
  exact ⟨g,gx,⟨D,sp,hg⟩,g',gg,lift q ((sp' q).mpr seed) y yc qy⟩

/-- γ 在临界点像以下且已由更低坐标表示，便不是生成元。 -/
theoremₛ Eg_span_d.not_generator_l (gd : M.mem γ d') (rep : Eg_span_d ω X j d γ γ) :
    ¬ Eg_generator_d ω X j d γ := by
  obtain_dep ⟨n,nw,q,inj,val⟩ := rep
  have seed := inj.1.mono_target_l (crit.ordinal_image.transitive γ gd)
  exact fun no => no ⟨n,nw,q,inj,val.restrict_l Z hw src emb crit.image nw seed crit.image gd⟩

/-- 低函数表示。若 C 属于低层，目标值落在 j(C) 内，则代表函数本身属于低层。 -/
theoremₛ Eg_span_d.low_function_l (ty : M.TransitiveSet Y) (cd : M.MemberSubset χ d')
    (ol : M.IsOrdinal L) (high : ∀ γ, M.mem γ L → Eg_generator_d ω X j d γ → M.mem γ χ)
    (ob : M.IsOrdinal β) (lv : Ja_value_d A β V) (agree : Ra_agree_d d V X)
    (cv : M.mem C V) (cc : Rd_entry_d C c' j) (yc : M.mem y c') (rep : Eg_span_d ω X j d L y) :
    ∃ n q f, M.mem n ω ∧ Co_inj0_d n χ q ∧ M.mem f V ∧ Ep_fun_d d C n f ∧ Ee_value_d j q f y := by
  obtain_dep ⟨n,nw,q,inj,at'⟩ := rep.reduce_l Z hw src emb crit ty cd ol high
  obtain_dep ⟨f,fx,fun',val⟩ := at'.restrict_l Z hw src emb crit.image nw (inj.1.mono_target_l cd) cc yc
  obtain_dep ⟨D,dv,space⟩ := ja_finite_space_l Z hw ob lv agree.index nw
  have sp : Ep_space_d d n D := fun u => (space u).trans ⟨fn0_of_function_l k,fn0_function_l k⟩
  obtain_dep ⟨P,pv,prod⟩ := ja_prod_l k (ja_value_closed_l K ob lv).1 dv cv
  have sub : M.MemberSubset f P := by
    intro p pf
    obtain_dep ⟨x,xd,z,zc,tag⟩ := (fun'.at_l Z.1 sp).1 p pf
    exact (prod p).mpr ⟨x,xd,z,zc,tag⟩
  exact ⟨n,q,f,nw,inj,agree.subset_l k (ja_value_closed_l K ob lv).1 src.closed pv fx sub,fun',val⟩

end YesMetaZFC.SetTheory.LargeCardinal
