import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseReading
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.FilterBranch
import YesMetaZFC.Model.Forcing.Ground.FilterDecision
open scoped YesMetaZFC.Tactic.Slim

/-! # 从小坍缩覆盖到规范实数名的逐侧稠密判定

较小秩层的标签只需逐个正确读出前缀。外层取投影分支，
把同步要求压回 ω 和条件域的积。这里不要求双树本身在较小秩层。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theoremₛ tr_samples_l (hN : N.Models ZF) (hM : M.Models ZF)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y)
    {ω P R τ L} (hw : N.IsOmega ω) (O : Cond_order_d N P R P)
    (label : Ap_label_d ω P R τ L) {G} (gen : Generic_d M (e P) (e R) (e P) G) (g : Generic_d N P R P (G ∘ e))
    (j : N.Domain → (extension_l N hN P R P (G ∘ e)).Domain)
    (base : ∀ t, Gval_d N P R P (G ∘ e) t (j t))
    (k : M.Domain → (extension_l M hM (e P) (e R) (e P) G).Domain)
    (full : ∀ a y, y ∈ k a ↔ ∃ b, M.mem b a ∧ k b = y)
    {x y} (value : Qval_d N P R P (G ∘ e) τ x)
    (real : Fn0_d (j ω) (j ω) x) (read : Fn_read_d (k ∘ e) j x y) :
    Tr_samples_d hM k (e ω) (e L) y := by
  let U := extension_l N hN P R P (G ∘ e)
  let V := extension_l M hM (e P) (e R) (e P) G
  have hU := preserves_zf_l O hN g
  obtainₛ p from g.inhabited
  obtain ⟨l,checks,jf,ji⟩ := check_map_l O hN g hp
  have eq := funext fun a => (gval_check_map_l O hN g hp l checks a (j a)).mp (base a)
  subst l
  have clock := image_omega_kp_l j ji jf hN (ZF.modelsKP hU) hw
  intro m hm
  obtain ⟨n,hn,rfl⟩ := (ef ω m).mp hm
  obtain ⟨s,fs,cut⟩ := ground_prefix_l hN hU j ji jf hw clock (fn0_function_l (ZF.modelsKP hU) real) hn
  have sub : U.MemberSubset (j s) x := by
    intro z hz
    obtain ⟨a,b,pair⟩ := cut.1 z hz
    obtain ⟨v,pv,hv⟩ := ((cut.2 a b).mp ⟨z,pair,hz⟩).2
    exact kpair_unique_l U hU.1 pv pair ▸ hv
  obtain ⟨q,gq,tag⟩ := (ap_tag_value_l hN O g (base s) value).mpr sub
  have fn := fn0_of_function_l (ZF.modelsKP hN) fs
  have fn' : Fn0_d (e n) (e ω) (e s) := by
    transferₛ from fn via [delta0_image_l e ei ef] using [hN.1,hM.1] reading fn0_sat_l
  have entry := (label q (g.proper q gq).1 n hn s fn).mpr tag
  refine ⟨e s,e q,fn',gq,(image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hN)) hM.1 q s L).mp entry,?_⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := (full (e s) z).mp hz
  obtain ⟨t,ht,rfl⟩ := (ef s a).mp ha
  obtain ⟨i,d,pair⟩ := fs.1.1 t ht
  have jm := (jf s (j t)).mpr ⟨t,ht,rfl⟩
  have edge : Entry_d V (k (e i)) (k (e d)) y :=
    (read _ _).mpr ⟨i,d,rfl,rfl,j t,image_kpair_l j jf pair,sub _ jm⟩
  obtain ⟨r,pr,hr⟩ := edge
  haveₛ hV := preserves_zf_l via [image_cond_order_l (ZF.modelsKP hN) hM.1 e ei ef O,gen]
  have ev : KPair_d V (k (e t)) (k (e i)) (k (e d)) := image_kpair_l k full (image_kpair_l e ef pair)
  exact kpair_unique_l V hV.1 pr ev ▸ hr

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 采用外部可数的背景作检验。实数、树及覆盖证书均为背景内部的对象。 -/
theoremₛ tc_ready_countable_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {N : Structure.{u}} (native : N.Models ZF)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y)
    (sub : ∀ a y, M.MemberSubset y (e a) → ∃ b, e b = y)
    {w d μ P R U : N.Domain} (hw : N.IsOmega w)
    (fa : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) d w μ)
    (prod : Fp_product_d native w d P R) (seq : Wd_sequence_d I (e w) (e d))
    {B} (baire : Baire_d I (e w) B) (set : Tc_each_d I (e w) (e d) B (e U)) :
    Rp_ready_d native w d P R U := by
  have clock := baire.1
  have O := prod.order_l native
  have prod' := prod.ground_image_l native Z e ei ef hw clock fa
  have L := prod'.order_l Z
  have fa' := image_function_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) e ei ef fa
  have edge := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP native)) Z.1
  intro r nr τ p tp b hb bp
  have eb := (image_member_l e ei ef).mpr hb
  obtain ⟨G,gen,gb⟩ := internal_generic_l L s onto eb
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) (e P) (eq ▸ eb))
  have g := gen.ground_pull_l (ZF.modelsKP native) Z.1 e ei ef
  have gp := g.upward b p gb (name_entry_l N nr.name tp).2 bp
  obtain ⟨j,cj,_,_⟩ := check_map_l O native g gp
  obtain ⟨k,ck,kf,ki⟩ := check_map_l L Z gen gb
  have base a := (gval_check_map_l O native g gp j cj a (j a)).mpr rfl
  have ground a := (gval_check_map_l L Z gen gb k ck a (k a)).mpr rfl
  obtain ⟨D,vr,read⟩ := nr.value_l native hw fa prod g
  obtain ⟨x,vx⟩ := name_value_l (R := R) (z := P) (U := G ∘ e) (name_entry_l N nr.name tp).1
  have old := (read x).mp ((qval_mem_l O native g vr).mpr ⟨τ,p,tp,gp,vx⟩)
  obtain ⟨y,real,moved⟩ := old.ground_image_l native Z e ei ef hw clock fa prod g gen
    (fun _ => Iff.rfl) j base k ground
  obtain ⟨A,label⟩ := ap_label_l native hw P R τ
  have sample := tr_samples_l native Z e ei ef hw O label gen g j base k kf vx
    (old.function_l native hw fa prod g j base) moved
  let E := extension_l M Z (e P) (e R) (e P) G
  have hE := preserves_zf_l L Z gen
  obtain ⟨Γ,Y,F,T,S,trees,yes,no,either⟩ := set.product_l hZFC clock seq fa' prod' gen k ground real
  have side {V} (tree : Tree_d F V) {C : N.Domain}
      (sound : ∀ x, Tp_projection_d I (e w) (e w) Y F V x → M.mem x (e C))
      (hit : Tp_projection_d (kp_pair_l (ZF.modelsKP hE)) (k (e w)) (k (e w)) (k Y) (k F) (k V) y) :
      ∃ q, N.mem q P ∧ Entry_d N q b R ∧ Ap_side_d w C P R τ q := by
    obtain ⟨z,hz,zb,safe⟩ := tr_generic_side_l Z clock trees.letters trees.sequences tree sound L gen gb
      k ground sample hit
    obtain ⟨q,hq,rfl⟩ := (ef P z).mp hz
    exact ⟨q,hq,(edge q b R).mpr zb,A,label,ul_side_pull_l native Z e ei ef sub safe⟩
  rcases either with pos | neg
  · obtain ⟨q,hq,qb,h⟩ := side trees.pos yes pos
    exact ⟨q,hq,qb,Or.inl h⟩
  · obtain ⟨B',base'⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP native)) native hw
    letₛ C := ⟪t ∈ B' | t ∉ U⟫
    have sound x (h : Tp_projection_d I (e w) (e w) Y F S x) : M.mem x (e C) := by
      have ⟨_,_,_,fx,_⟩ := h
      have hx := fn0_of_function_l (ZF.modelsKP Z) fx
      obtain ⟨t,ft,rfl⟩ := image_fn_pull_l native Z e ei ef sub hx
      exact (image_member_l e ei ef).mpr ((hC t).mpr ⟨(base'.2 t).mpr (fn0_function_l (ZF.modelsKP native) ft),
        fun hu => no _ h ((image_member_l e ei ef).mpr hu)⟩)
    obtain ⟨q,hq,qb,h⟩ := side trees.neg sound neg
    exact ⟨q,hq,qb,Or.inr ⟨C,fun z hz => ((hC z).mp hz).2,h⟩⟩

theoremₛ Tc_each_d.regular_countable_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω η B A} (seq : Wd_sequence_d I ω η) (base : Baire_d I ω B) (set : Tc_each_d I ω η B A) :
    Rp_regular_d Z ω η B A := by
  refine ⟨base,set.1,?_⟩
  intro b V W θ model rank N native w d μ P R U ew ed eu hw fa prod
  exact tc_ready_countable_l hZFC s onto native Subtype.val (fun _ _ h => Subtype.ext h)
    (smem_full_l I model (v_transitive_l I rank))
    (fun a y h => ⟨⟨y,v_subset_mem_l I rank a.property h⟩,rfl⟩) hw fa prod
    (ew.symm ▸ ed.symm ▸ seq) (ew.symm ▸ base) (ew.symm ▸ ed.symm ▸ eu.symm ▸ set)

end YesMetaZFC.SetTheory.LargeCardinal
