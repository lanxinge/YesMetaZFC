import YesMetaZFC.SetTheory.Pmax.Closure.NativeTruth
import YesMetaZFC.Model.Forcing.Collapse.WeakFinite

/-! # 工作条件的完整初等图上推到良基背景 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {W : Structure.{u}} {M : Structure.{v}}

/-- 背景的每个有限程序回到源中的同一张指令图，故实际完整码集保持完整。 -/
theorem cl_scode_image_l (K : W.Models KP) (L : M.Models KP) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    (wf : WellFounded W.mem) {ω C : W.Domain} (hw : W.IsOmega ω) (nw : M.IsOmega (e ω))
    (codes : Scode_d (kp_pair_l K) ω C) : Scode_d (kp_pair_l L) (e ω) (e C) := by
  have mem {a b : W.Domain} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have pg {n F : W.Domain} := image_sfm_kp_l e ei full K L (n := n) (F := F) hw nw
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K ω ω
  obtain ⟨Q,letters⟩ := KP.kprod_exists_l K ω P
  have move {A B C : W.Domain} (h : W.IsCartesianProduct (kp_pair_l K) A B C) :=
    image_product_l (hEM := K.1) (hPM := KP.exists_pair K) (hEN := L.1) (hPN := KP.exists_pair L) e ei full h
  intro a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := (full C a).mp ha
    obtain_dep ⟨n,F,r,code,program,root⟩ := (codes b).mp hb
    exact_pack ⟨e n,e F,e r,image_kpair_l e full code,pg.mp program,mem.mpr root⟩
  · rintro ⟨n,F,r,code,program,root⟩
    obtain ⟨m,mw,rfl⟩ := (full ω n).mp program.1
    have fn := sfm_letter_function_l L nw program (move prod) (move letters)
    obtain ⟨G,_,rfl⟩ := image_finite_function_weak_pull_l K L.1 wf e ei full hw mw (fn0_of_function_l L fn)
    obtain ⟨s,sm,rfl⟩ := (full m r).mp root
    obtain ⟨b,bc⟩ := (kp_pair_l K).total G s
    have eq : e b = a := kpair_unique_l M L.1 (image_kpair_l e full bc) code
    exact (full C a).mpr ⟨b,(codes b).mpr ⟨m,G,s,bc,pg.mpr program,sm⟩,eq⟩

/-- 源的完整初等图在背景仍完整初等。背景赋值只在程序实际读取的有限初段回拉，
    再补成源的完整赋值，因而不要求整个背景赋值已在源中。 -/
theorem cl_smap_image_l (K : W.Models KP) (Z : M.Models ZF) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    (wf : WellFounded M.mem) (sep : Sep_schema_d W) {ω κ c d X R Y S j E D : W.Domain}
    (lim : W.IsLimitOrdinal κ) (branch : Mb_branch_schema_d W κ) (sub : W.MemberSubset ω κ)
    (hw : W.IsOmega ω) (nw : M.IsOmega (e ω))
    (left : Smdl_d (kp_pair_l K) c X R) (right : Smdl_d (kp_pair_l K) d Y S)
    (space : W.IsFunctionSpace (kp_pair_l K) E ω X) (spaceD : W.IsFunctionSpace (kp_pair_l K) D ω Y)
    (map : Smap_d (kp_pair_l K) ω c d X Y j) :
    Smap_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e c) (e d) (e X) (e Y) (e j) := by
  let L := ZF.modelsKP Z
  let I := kp_pair_l K
  let J := kp_pair_l L
  have mem {a b : W.Domain} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have wf' : WellFounded W.mem := Subrelation.wf (fun h => mem.mpr h) (InvImage.wf e wf)
  have entry := image_entry_iff_l e ei full (KP.exists_pair K) L.1
  have j' := image_injection_l (hEN := L.1) (hPN := KP.exists_pair L) e ei full map.1
  obtain_dep ⟨C,codes,_⟩ := map.2
  have codes' := cl_scode_image_l K L e ei full wf' hw nw codes
  obtain ⟨E',space'⟩ := ZF.exists_functionSpace Z J (e ω) (e X)
  obtain ⟨D',spaceD'⟩ := ZF.exists_functionSpace Z J (e ω) (e Y)
  have left' := image_smdl_l e ei full K L left
  have right' := image_smdl_l e ei full K L right
  refine ⟨j',e C,codes',fun a f g ha hf hg assign => ?_⟩
  obtain ⟨a₀,ha₀,rfl⟩ := (full C a).mp ha
  obtain_dep ⟨n,F,r,code,program,root⟩ := (codes a₀).mp ha₀
  have pg' := (image_sfm_kp_l e ei full K L hw nw).mp program
  have root' := mem.mpr root
  obtain_dep ⟨b',bw',bound⟩ := sbound_exists_l J Z nw pg'
  obtain ⟨b,bw,rfl⟩ := (full ω b').mp bw'
  have bω := hw.transitive K b bw
  have bω' := nw.transitive L (e b) bw'
  obtain ⟨s',cut⟩ := ZF.exists_restriction Z J f (e b)
  obtain_dep ⟨s,fs,eS⟩ := image_finite_function_weak_pull_l K L.1 wf' e ei full hw bw
    (fn0_of_function_l L (cut.isSetFunctionFromTo hf bω'))
  obtain ⟨x,xX⟩ := left.2.1
  obtain_dep ⟨p,fp,sp,_⟩ := wfc_fill_l K fs bω xX
  obtain ⟨q,co⟩ := cp0_exists_l K fp (fn0_of_function_l K map.1.1)
  have hp := (space p).mpr (fn0_function_l K fp)
  have hq := (spaceD q).mpr (fn0_function_l K co.1)
  have hp' := (space' (e p)).mpr (fn0_function_l L (image_fn0_weak_l K L.1 e ei full fp))
  have hq' := (spaceD' (e q)).mpr (fn0_function_l L (image_fn0_weak_l K L.1 e ei full co.1))
  have agree i (ib : W.mem i b) : ∃ x, Rd_entry_d (e i) (e x) f ∧ Rd_entry_d i x p := by
    obtain_dep ⟨x,_,ix⟩ := fs.2.1 i ib
    have ix' := ((cut.2 (e i) (e x)).mp (eS ▸ (entry i x s).mp ix)).2
    obtain_dep ⟨z,tag,zs⟩ := ix
    exact ⟨x,ix',z,tag,sp z zs⟩
  have eq₀ : Senv_agree_d J (e b) f (e p) := by
    intro i x hi
    obtain ⟨k,kb,rfl⟩ := (full b i).mp hi
    obtain_dep ⟨a,ka,kp⟩ := agree k kb
    have kp' := (entry k a p).mp kp
    exact ⟨fun kx => hf.1.2 (e k) (e a) x ka kx ▸ kp',
      fun kx => ((space' (e p)).mp hp').1.2 (e k) (e a) x kp' kx ▸ ka⟩
  have eq₁ : Senv_agree_d J (e b) g (e q) := by
    intro i y hi
    obtain ⟨k,kb,rfl⟩ := (full b i).mp hi
    obtain_dep ⟨a,ka,kp⟩ := agree k kb
    obtain_dep ⟨x,xX,ax⟩ := map.1.1.2.2 a (fp.bound_l kp).2
    have kx := assign (e k) (bω' (e k) hi) (e a) (e x) ka ((entry a x j).mp ax)
    have kq := (entry k x q).mp ((co.entry_l fp (fn0_of_function_l K map.1.1)).mpr ⟨a,kp,ax⟩)
    exact ⟨fun ky => hg.1.2 (e k) (e x) y kx ky ▸ kq,
      fun ky => ((spaceD' (e q)).mp hq').1.2 (e k) (e x) y kq ky ▸ kx⟩
  have read₀ := ssat_spaces_l J Z (R := e R) pg' bound space' space' bω' bω' root' ((space' f).mpr hf) hp' eq₀
  have read₁ := ssat_spaces_l J Z (R := e S) pg' bound spaceD' spaceD' bω' bω' root' ((spaceD' g).mpr hg) hq' eq₁
  have tf := cl_ssat_image_l K Z e ei full wf sep (R := R) lim branch sub hw nw program root space space' hp
  have tg := cl_ssat_image_l K Z e ei full wf sep (R := S) lim branch sub hw nw program root spaceD spaceD' hq
  have truth := map.ssat_l I K.1 left right program root space spaceD hp hq
    (fun k _ x y kx xy => (co.entry_l fp (fn0_of_function_l K map.1.1)).mpr ⟨x,kx,xy⟩)
  have form : Sformula_d J (e ω) (e a₀) (e n) (e F) (e r) := ⟨image_kpair_l e full code,pg',root'⟩
  exact (satisfies_decode_l J L.1 left' form space').trans
    (read₀.trans (tf.symm.trans (truth.trans (tg.trans (read₁.symm.trans (satisfies_decode_l J L.1 right' form spaceD').symm)))))

end YesMetaZFC.SetTheory.Pmax
