import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSkolemImage

/-! # 由 κ 与 κ² 码同像推出全部遗传片段同像

只比较同一还原中的两张图。传递容器、其编号和逆图都在 E，
因此第二张图只需定义在包含 E 的传递集上。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T X Y m : M.Domain}
  {Φ : List Lr_formula}

section
variable (Z : M.Models ZF) (h : Dj_bounded_map_d X Y m)
include Z h

theoremₛ Dj_bounded_map_d.part_iso_l {D R H f D' R' H' f'}
    (dd : Rd_entry_d D D' m) (rr : Rd_entry_d R R' m)
    (hh : Rd_entry_d H H' m) (ff : Rd_entry_d f f' m)
    (iso : Wc_iso_d D R H f) : Wc_iso_d D' R' H' f' := by
  let φ := wc_iso_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  let ρ (a b c d : M.Domain) : Env M 4 := ⟨fun i => [a,b,c,d].get i,fun _ => a⟩
  have read a b c d : Formula.satisfies (ρ a b c d) φ ↔ Wc_iso_d a b c d := wc_iso_sat_l Z.1 ..
  have law := h.delta (φ := φ) (wc_iso_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ D R H f) (ρ D' R' H' f') (Fin.cases dd (Fin.cases rr (Fin.cases hh (Fin.cases ff (fun i => i.elim0)))))
  exact (read D' R' H' f').mp (law.mp ((read D R H f).mpr iso))

theoremₛ Dj_bounded_map_d.part_entry_l {a b p a' b' p'}
    (aa : Rd_entry_d a a' m) (bb : Rd_entry_d b b' m)
    (pp : Rd_entry_d p p' m) (ab : Rd_entry_d a b p) : Rd_entry_d a' b' p' := by
  let φ := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (x y z : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => z)),fun _ => x⟩
  have read x y z : Formula.satisfies (ρ x y z) φ ↔ Rd_entry_d x y z := rd_entry0_sat_l Z.1 ..
  have law := h.delta (φ := φ) (rd_entry0_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ a b p) (ρ a' b' p') (Fin.cases aa (Fin.cases bb (fun _ => pp)))
  exact (read a' b' p').mp (law.mp ((read a b p).mpr ab))

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z _ hd.1⟩ : D.Domain)
variable (next : D.IsHartogsNumber J t d)
  (sub : M.MemberSubset E X)
  (same : ∀ x, M.mem x E → Ra_bounded_d κ x → ∀ y, Rd_entry_d x y j → Rd_entry_d x y m)
include hw inf hd bad g next sub same

theoremₛ Dj_reduction_d.part_agree_l (h : Dj_bounded_map_d X Y m) :
    ∀ x, M.mem x E → ∀ y, Rd_entry_d x y j → Rd_entry_d x y m := by
  intro x xe y xy
  obtain_dep ⟨H,_,_,he,_,_,tr,xh,_⟩ := g.part_inside_l C hw inf hd bad xe
  obtain_dep ⟨f,fe,inj⟩ := g.index_l Z hw hd.1 bad.ordinal ((hd.2 ω (hw.isOrdinal k)).mpr inf.2) next he
  obtain_dep ⟨S₀,R,p,se,sk,re,rq,pe,iso⟩ := g.part_code_l C hw inf hd bad he tr fe inj
  have read u (ue : M.mem u E) := g.toLr_map_d.value_l (g.subLevel u (g.subPart u ue))
  obtain_dep ⟨s,ss⟩ := read _ se
  obtain_dep ⟨r,rr⟩ := read _ re
  obtain_dep ⟨q,pq⟩ := read _ pe
  obtain_dep ⟨V,hv⟩ := read _ he
  obtain_dep ⟨W,_,hw'⟩ := h.graph.2.1 H (sub _ he)
  obtain_dep ⟨w,_,pw⟩ := h.graph.2.1 p (sub _ pe)
  have i₁ := g.toDj_lift_d.iso_image_l Z hw ss rr hv pq iso
  have i₂ := h.part_iso_l Z (same S₀ se (.inl sk) s ss)
    (same R re ((ra_bounded_iff_l g.square).mpr (.inr rq)) r rr) hw' pw iso
  obtain_dep ⟨i,is',ix⟩ := iso.onto x xh
  have ie := g.sourceTrans S₀ se i is'
  obtain_dep ⟨z,iz⟩ := read _ ie
  obtain_dep ⟨v,_,xv⟩ := h.graph.2.1 x (sub _ xe)
  have zy := (g.toLr_map_d.entry_l Z hw iz xy pq).mp ix
  have zv := h.part_entry_l Z (same i ie (.inl (g.limit.1.transitive i (sk i is'))) z iz) xv pw ix
  have eq : y = v := wc_value_unique_l Z.1 (ZF.separates_l Z) (i₁.well_founded_l k)
    ⟨q,i₁.graph_l,zy⟩ ⟨w,i₂.graph_l,zv⟩
  exact eq.symm ▸ xv

theoremₛ Dj_reduction_d.no_low_generated_l {a R c L b V d' N U' s p}
    (oa : M.IsOrdinal a) (lx : Ja_value_d R a X)
    (ob : M.IsOrdinal b) (ly : Ja_value_d V b Y) (cv : Dj_core_d k ω V)
    (src : Spred_d I c X R L) (dst : Spred_d I d' Y V N)
    (f : Spred_s1map_d I c L d' N m src.1 dst.1)
    (cut : Ra_cut_d U' X R) (gen : Ra_generated_d k ω U' X s p) (se : M.mem s E) : False := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) lx
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) ly
  have h : Dj_bounded_map_d X Y m := ⟨tx,ty,fn0_of_function_l k f.inject.1,
    fun dp cp ρ σ par => (f.s0_l I).base_l I k src dst tx ty dp cp ρ σ par⟩
  exact g.no_generated_part_l C hw inf oa lx ob ly cv src dst f cut gen hd bad se
    (g.part_agree_l C hw inf hd bad next sub same h)

end YesMetaZFC.SetTheory.InnerModel
