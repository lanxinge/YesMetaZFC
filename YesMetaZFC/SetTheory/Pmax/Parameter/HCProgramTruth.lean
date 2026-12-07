import YesMetaZFC.SetTheory.Pmax.Parameter.HCSourceFormula
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSequence
import YesMetaZFC.Model.SetTheory.Internal.TruthImage
import YesMetaZFC.SetTheory.HereditarySequences

/-! # 遗传可数层读取全部内部有限程序 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
/-- 真值证书只保存有限赋值。完整赋值与该有限赋值在程序可访问的位置一致。 -/
set_predicate Kh_program_cert_d / kh_program_cert_m (ω X R J L n F r f b E C H s) in M using K, K.1 :=
  ⟪Fb_program_d(ω,b,n,L,F) ∧ r ∈ n ∧ Fv_space_d(b,X,J,E) ∧
    Fv_eval_d(b,X,R,E,n,L,F,C,H) ∧ s ∈ E ∧
    (∀ i ∈ b, ∀ x ∈ X, rd_entry0_sat_l(i,x,f) ↔ rd_entry0_sat_l(i,x,s)) ∧ Fv_at_d(C,H,r,s)⟫

theorem kh_program_cert_delta_l {d} (ω X R J L n F r f b E C H s : Term d) :
    (kh_program_cert_m ω X R J L n F r f b E C H s).IsDelta0 :=
  .conj (fb_program_delta_l ..) (.conj (.mem ..) (.conj (fv_space_delta_l ..)
    (.conj (fv_eval_delta_l ..) (.conj (.mem ..)
      (.conj (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) (fv_at_delta_l ..))))))

variable (K : M.Models KP) in
set_predicate Kh_program_d / kh_program_m (ω X R J L n F r f) in M using K, K.1 :=
  ⟪∃ b E C H s, Kh_program_cert_d(ω,X,R,J,L,n,F,r,f,b,E,C,H,s)⟫

variable (K : M.Models KP) in
set_predicate Kh_unary_d / kh_unary_m (ω X R J L n F r i f x) in M using K, K.1 :=
  ⟪∃ g, Se_update0_d(ω,X,f,i,x,g) ∧ Kh_program_d(ω,X,R,J,L,n,F,r,g)⟫

variable (K : M.Models KP) in
set_predicate Kh_binary_d / kh_binary_m (ω X R J L n F r i j f x y) in M using K, K.1 :=
  ⟪∃ g, Se_update0_d(ω,X,f,i,x,g) ∧ Kh_unary_d(ω,X,R,J,L,n,F,r,j,g,y)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 真值表的每行是有限赋值空间的子集。其实际值域用内部程序长度计数，
    所以即使容纳所有满足赋值，值域和整张表也在原遗传片段中。 -/
theorem kh_program_table_l {ω χ U X R J L n F b : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U)
    (jU : M.mem J U) (words : Fseq_space_d I ω X J) (program : Fb_program_d K ω b n L F) :
    ∃ E C H, M.mem E U ∧ M.mem C U ∧ M.mem H U ∧ M.IsFunctionSpace I E b X ∧
      Fv_eval_d K b X R E n L F C H := by
  let lim := reg.isLimitOrdinal
  obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace Z I b X
  have finite := (fv_space_l K program.1 words).mpr space
  have eU := ZF.h_subsets_l I Z lim layer jU E finite.1
  have pg := (program.read_l Z hw).1
  obtain_dep ⟨H,run⟩ := seval_exists_l I Z X R E F pg.2.1.1
  obtain_dep ⟨C,range⟩ := ZF.exists_range_of_setFunction Z I run.1.2.1 run.1.2.2
  have fn : M.IsSetFunctionFromTo I H n C :=
    ⟨run.1.2.1,run.1.2.2,fun i hi => (run.1.2.2 i).mp hi |>.imp fun B h => ⟨(range B).mpr ⟨i,h⟩,h⟩⟩
  have cert := fv_eval_of_l Z hw program space run (fn0_of_function_l K fn)
  have subset B (BC : M.mem B C) : M.MemberSubset B E := by
    obtain_dep ⟨i,iB⟩ := (range B).mp BC
    obtain_dep ⟨a,aL,ia⟩ := program.2.2.1.2.1 i (fn.input_mem_of_pairMember iB)
    exact (cert.2 i (fn.input_mem_of_pairMember iB) a aL B BC ia iB).1
  obtain_dep ⟨id,ii⟩ := ZF.exists_identityBijection Z I n
  have count := ZF.ordinal_image_bound_l I Z pg.2.1.1 ⟨id,ii.1⟩ fn
    (fun B BC => ((range B).mp BC).imp fun i h => ⟨fn.input_mem_of_pairMember h,h⟩)
  have nχ := lim.1.transitive ω wχ n pg.1
  have cU := ZFC.h_small_closed_l I CM hw reg wχ layer
    (fun B BC => ZF.h_subsets_l I Z lim layer eU B (subset B BC)) nχ count
  have nU := ZF.h_ordinal_l I Z lim layer nχ
  exact_pack ⟨E,C,H,eU,cU,kq_function_hmem_l Z hw lim wχ layer nU cU fn,space,cert⟩

/-- 对同一内部程序和完整赋值，有界真值证书可在同一个 Hχ 中取得，
    并且它精确读回原满足关系。 -/
theorem kh_program_small_l {ω χ U X R J L n F r f E₀ : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U)
    (jU : M.mem J U) (words : Fseq_space_d I ω X J) (pg : Sfm_d I ω n F)
    (fn : Fn0_d n L F) (hr : M.mem r n) (space₀ : M.IsFunctionSpace I E₀ ω X) (f₀ : M.mem f E₀) :
    Ssat_d I X R E₀ F n r f ↔ ∃ b E C H s, M.mem b U ∧ M.mem E U ∧ M.mem C U ∧ M.mem H U ∧
      M.mem s U ∧ Kh_program_cert_d K ω X R J L n F r f b E C H s := by
  have ff := (space₀ f).mp f₀
  have compare {b E s} (hb : M.mem b ω) (bound : Sbound_d I F b)
      (space : M.IsFunctionSpace I E b X) (sE : M.mem s E)
      (agree : Senv_agree_d I b f s) :=
    ssat_spaces_l I Z (R := R) pg bound space₀ space (hw.transitive K b hb) (fun _ h => h) hr f₀ sE agree
  constructor
  · intro yes
    obtain_dep ⟨b,hb,bound⟩ := sbound_exists_l I Z hw pg
    have pr := fb_program_of_l K pg hb bound fn
    obtain_dep ⟨E,C,H,eU,cU,hU,space,cert⟩ := kh_program_table_l CM hw reg wχ layer jU words pr
    obtain_dep ⟨s,cut⟩ := ZF.exists_restriction Z I f b
    have sE := (space s).mpr (cut.isSetFunctionFromTo ff (hw.transitive K b hb))
    have agree : Senv_agree_d I b f s := fun i x hi => ((cut.2 i x).trans (and_iff_right hi)).symm
    have at₀ := (cert.truth_l Z hw pr space hr).mpr ((compare hb bound space sE agree).mp yes)
    have bs := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer (reg.isCardinal.1.transitive ω wχ b hb)
    exact_pack ⟨b,E,C,H,s,bs,eU,cU,hU,ZF.h_transitive_l I Z layer _ eU _ sE,
      pr,hr,(fv_space_l K hb words).mpr space,cert,sE,fun i hi x _ => agree i x hi,at₀⟩
  · rintro ⟨b,E,C,H,s,_,_,_,_,_,cert⟩
    obtain_dep ⟨pr,_,space,run,sE,agree,at₀⟩ := cert
    have space := (fv_space_l K pr.1 words).mp space
    have fs := (space s).mp sE
    have same : Senv_agree_d I b f s := fun i x hi =>
      ⟨fun h => (agree i hi x (ff.output_mem_of_pairMember h)).mp h,
        fun h => (agree i hi x (fs.output_mem_of_pairMember h)).mpr h⟩
    exact (compare pr.1 (pr.read_l Z hw).2 space sE same).mpr ((run.truth_l Z hw pr space hr).mp at₀)

/-- 在同一个遗传片段中解释完整查询。证书的所有存在量词确实落在这个片段内。 -/
theorem kh_program_hc_l {ω χ U c Q E₀ : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U) (src : Smem_d I c U Q)
    (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X R J L n F r f : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (words : Fseq_space_d I ω X.val J.val)
    (pg : Sfm_d I ω n.val F.val) (fn : Fn0_d n.val L.val F.val) (hr : M.mem r.val n.val)
    (space₀ : M.IsFunctionSpace I E₀ ω X.val) (f₀ : M.mem f.val E₀) :
    Kh_program_d K₀ w X R J L n F r f ↔ Ssat_d I X.val R.val E₀ F.val n.val r.val f.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have read (b E C H s : N.Domain) :
      Kh_program_cert_d K₀ w X R J L n F r f b E C H s ↔
        Kh_program_cert_d K ω X.val R.val J.val L.val n.val F.val r.val f.val b.val E.val C.val H.val s.val := by
    let ρ : Env N 14 := ⟨fun i => [w,X,R,J,L,n,F,r,f,b,E,C,H,s].get i,fun _ => w⟩
    let x (i : Fin 14) : Term 14 := .bound i
    have move := smem_delta_image_l I src tr (kh_program_cert_delta_l
      (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13)) ρ
    have srcSat := kh_program_cert_sat_l K₀ ρ
      (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13)
    have dstSat := kh_program_cert_sat_l K (image_env_l (M := N) (N := M) Subtype.val ρ)
      (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13)
    exact we ▸ (srcSat.symm.trans (move.trans dstSat))
  have small := kh_program_small_l CM (R := R.val) hw reg wχ layer J.property words pg fn hr space₀ f₀
  constructor
  · rintro ⟨b,E,C,H,s,h⟩
    exact small.mpr ⟨b.val,E.val,C.val,H.val,s.val,b.property,E.property,C.property,H.property,s.property,(read b E C H s).mp h⟩
  · intro yes
    obtain_dep ⟨b,E,C,H,s,bU,eU,cU,hU,sU,h⟩ := small.mp yes
    exact_pack ⟨⟨b,bU⟩,⟨E,eU⟩,⟨C,cU⟩,⟨H,hU⟩,⟨s,sU⟩,(read ⟨b,bU⟩ ⟨E,eU⟩ ⟨C,cU⟩ ⟨H,hU⟩ ⟨s,sU⟩).mpr h⟩

/-- 源中的实际函数资格与传递背景逐点一致。这里只用函数图的有界语法。 -/
theorem kh_function_iff_l {U c Q : M.Domain} (src : Smem_d I c U Q) (tr : M.TransitiveSet U)
    (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (a b f : (smdl_structure_l I (R := Q) src.1.2.1).Domain) :
    Fn0_d a b f ↔ Fn0_d a.val b.val f.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  let ρ : Env N 3 := ⟨fun i => [a,b,f].get i,fun _ => a⟩
  exact (fn0_sat_l K₀.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((smem_delta_image_l I src tr (fn0_delta_l ..) ρ).trans (fn0_sat_l Z.1 (image_env_l Subtype.val ρ) ..))

/-- 同一有界程序的合法性在两个传递载体中逐项一致。 -/
theorem kh_program_guard_l {U c Q : M.Domain} (src : Smem_d I c U Q) (tr : M.TransitiveSet U)
    (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w b n L F : (smdl_structure_l I (R := Q) src.1.2.1).Domain) :
    Fb_program_d K₀ w b n L F ↔ Fb_program_d K w.val b.val n.val L.val F.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  let ρ : Env N 5 := ⟨fun i => [w,b,n,L,F].get i,fun _ => w⟩
  exact (fb_program_sat_l K₀ ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((smem_delta_image_l I src tr (fb_program_delta_l ..) ρ).trans
      (fb_program_sat_l K (image_env_l Subtype.val ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

/-- 更新一份完整赋值时，实际更新图也属于原遗传片段。 -/
theorem kh_update_exists_l {ω χ U X i f x : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal χ)
    (wχ : M.mem ω χ) (layer : H_d I χ U) (xU : M.mem X U)
    (ff : M.IsSetFunctionFromTo I f ω X) (hi : M.mem i ω) (hx : M.mem x X) :
    ∃ g, M.mem g U ∧ Senv_update_d I f i x g ∧ M.IsSetFunctionFromTo I g ω X := by
  obtain_dep ⟨g,up,fn⟩ := senv_update_exists_l I Z ff hi hx
  exact ⟨g,kq_function_hmem_l Z hw lim wχ layer (ZF.h_ordinal_l I Z lim layer wχ) xU fn,up,fn⟩

/-- 更新验证只检查实际定义域和值域，在同一个遗传片段中双向读取。 -/
theorem kh_update_iff_l {U c Q : M.Domain} (src : Smem_d I c U Q) (tr : M.TransitiveSet U)
    (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X i f x g : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (ff : M.IsSetFunctionFromTo I f.val w.val X.val) (hi : M.mem i.val w.val) (hx : M.mem x.val X.val) :
    Se_update0_d w X f i x g ↔ Senv_update_d I f.val i.val x.val g.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  let ρ : Env N 6 := ⟨fun j => [w,X,f,i,x,g].get j,fun _ => w⟩
  exact (se_update0_sat_l K₀.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((smem_delta_image_l I src tr (se_update0_delta_l ..) ρ).trans
      ((se_update0_sat_l Z.1 (image_env_l (M := N) (N := M) Subtype.val ρ)
          (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).trans
        (se_update0_l K (fn0_of_function_l K ff) hi hx)))

/-- 单次赋值更新的真值与原分离程序使用的查询逐值相同。 -/
theorem kh_unary_hc_l {ω χ U c Q E₀ : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U) (src : Smem_d I c U Q)
    (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X R J L n F r i f x : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (words : Fseq_space_d I ω X.val J.val)
    (pg : Sfm_d I ω n.val F.val) (fn : Fn0_d n.val L.val F.val) (hr : M.mem r.val n.val)
    (space₀ : M.IsFunctionSpace I E₀ ω X.val) (f₀ : M.mem f.val E₀)
    (hi : M.mem i.val ω) (hx : M.mem x.val X.val) :
    Kh_unary_d K₀ w X R J L n F r i f x ↔
      ∃ g, Senv_update_d I f.val i.val x.val g ∧ Ssat_d I X.val R.val E₀ F.val n.val r.val g := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have ff := (space₀ f.val).mp f₀
  obtain_dep ⟨a,aU,up,fg⟩ := kh_update_exists_l CM hw reg.isLimitOrdinal wχ layer X.property ff hi hx
  let g : N.Domain := ⟨a,aU⟩
  have read b := kh_update_iff_l CM src tr K₀ w X i f x b (we.symm ▸ ff) (we.symm ▸ hi) hx
  have code := kh_program_hc_l CM hw reg wχ layer src K₀ w X R J L n F r g we words pg fn hr space₀ ((space₀ _).mpr fg)
  constructor
  · rintro ⟨a,ua,h⟩
    have eq := senv_update_unique_l I Z.1 ((read a).mp ua) up
    have ea : a = g := Subtype.ext eq
    exact ⟨g.val,up,code.mp (ea ▸ h)⟩
  · rintro ⟨b,ub,h⟩
    have eq : b = g.val := senv_update_unique_l I Z.1 ub up
    exact ⟨g,(read g).mpr up,code.mpr (eq ▸ h)⟩

/-- 双次更新的有限证书精确读回原二元程序真值。 -/
theorem kh_binary_hc_l {ω χ U c Q E₀ : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U) (src : Smem_d I c U Q)
    (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X R J L n F r i j f x y : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (words : Fseq_space_d I ω X.val J.val)
    (pg : Sfm_d I ω n.val F.val) (fn : Fn0_d n.val L.val F.val) (hr : M.mem r.val n.val)
    (space₀ : M.IsFunctionSpace I E₀ ω X.val) (f₀ : M.mem f.val E₀)
    (hi : M.mem i.val ω) (hj : M.mem j.val ω) (hx : M.mem x.val X.val) (hy : M.mem y.val X.val) :
    Kh_binary_d K₀ w X R J L n F r i j f x y ↔
      Sbin_d I X.val R.val E₀ F.val n.val r.val i.val j.val f.val x.val y.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have ff := (space₀ f.val).mp f₀
  obtain_dep ⟨a,aU,up,fg⟩ := kh_update_exists_l CM hw reg.isLimitOrdinal wχ layer X.property ff hi hx
  let g : N.Domain := ⟨a,aU⟩
  have read b := kh_update_iff_l CM src tr K₀ w X i f x b (we.symm ▸ ff) (we.symm ▸ hi) hx
  have code := kh_unary_hc_l CM hw reg wχ layer src K₀ w X R J L n F r j g y we words pg fn hr space₀
    ((space₀ _).mpr fg) hj hy
  refine Iff.trans ?_ (sbin_update_l I Z.1 up).symm
  constructor
  · rintro ⟨a,ua,h⟩
    have eq := senv_update_unique_l I Z.1 ((read a).mp ua) up
    have ea : a = g := Subtype.ext eq
    exact code.mp (ea ▸ h)
  · intro h
    exact ⟨g,(read g).mpr up,code.mpr h⟩

/-- 在遗传片段中量化有限赋值时，所有背景有限函数都已经属于该片段。 -/
theorem kh_words_iff_l {χ U c Q : M.Domain} (layer : H_d I χ U)
    (reg : M.IsRegularCardinal I χ) (src : Smem_d I c U Q)
    (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X J : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (hw : M.IsOmega w.val) (wχ : M.mem w.val χ) :
    Sh_sequences_check_d w X J ↔ Fseq_space_d I w.val X.val J.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  have read n f := (kh_function_iff_l CM src tr K₀ n X f).trans
    ⟨fn0_function_l K,fn0_of_function_l K⟩
  have size {n f : M.Domain} (nw : M.mem n w.val) (fn : M.IsSetFunctionFromTo I f n X.val) :
      M.mem f U := kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer (tr _ w.property _ nw) X.property fn
  constructor
  · intro h f
    constructor
    · intro fJ
      obtain_dep ⟨n,nw,fn⟩ := (h ⟨f,tr _ J.property _ fJ⟩).mp ((mem _ J).mpr fJ)
      exact ⟨n.val,(mem n w).mp nw,(read n _).mp fn⟩
    · rintro ⟨n,nw,fn⟩
      let g : N.Domain := ⟨f,size nw fn⟩
      let j : N.Domain := ⟨n,tr _ w.property _ nw⟩
      exact (mem g J).mp ((h g).mpr ⟨j,(mem j w).mpr nw,(read j g).mpr fn⟩)
  · intro words f
    exact (mem f J).trans ((words f.val).trans ⟨fun ⟨n,nw,fn⟩ =>
      ⟨⟨n,tr _ w.property _ nw⟩,(mem _ w).mpr nw,(read _ f).mpr fn⟩,
      fun ⟨n,nw,fn⟩ => ⟨n.val,(mem n w).mp nw,(read n f).mp fn⟩⟩)

end YesMetaZFC.SetTheory.Pmax
