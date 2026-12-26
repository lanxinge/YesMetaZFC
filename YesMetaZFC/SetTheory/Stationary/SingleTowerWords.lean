import YesMetaZFC.SetTheory.Stationary.SingleTowerChecks
open scoped YesMetaZFC.Tactic.Slim

/-! # 坍塌时固定的字母表与有限词

两侧模型都传递地映入扩张，沿各自的映射拉回内部有限函数。
自然数段始终取自模型的 ω，不对模型的自然数作外部归纳。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G
variable (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
variable {j : M.Domain → (N).Domain} (image : ∀ x, Ft_image_d Z order generic x (j x))
local_alias "ZE" => preserves_zf_l (ct_order_l Z carrier order) Z generic
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
variable (fixed : π (j ω) = e ω) (nat : ∀ n, M.mem n ω → π (j n) = e n)
variable {β D U L i θ C J Y F : M.Domain}
  (ms : Ms_scheme_d Z ω β D U L i θ C J Y F)
  (low : M.mem δ β) (fix : π (j θ) = e θ)

include hw rank carrier image ei ef pi pf fixed in
theoremₛ ct_words_fixed_l {A B} (pair : M.IsCartesianProduct I A ω θ)
    (words : Fseq_space_d I ω A B) (ord : π (j θ) = e θ) :
    π (j A) = e A ∧ π (j B) = e B := by
  let J₀ := kp_pair_l (ZF.modelsKP ZN)
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have wn : (N).IsOmega (j ω) := by transferₛ from hw via elem reading Formula.satisfies_isOmega_iff
  have wp := image_omega_kp_l π pi pf ZN (ZF.modelsKP ZE) wn
  have we := image_omega_kp_l e ei ef Z (ZF.modelsKP ZE) hw
  have jp : (N).IsCartesianProduct J₀ (j A) (j ω) (j θ) := by
    transferₛ from pair via elem using [I,J₀,Z.1,ZN.1] reading Formula.satisfies_isCartesianProduct_iff
  have jw : Fseq_space_d J₀ (j ω) (j A) (j B) := by
    transferₛ from words via elem using [I,J₀,Z.1,ZN.1] reading fseq_space_sat_l
  have p := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) π pi pf jp
  have q := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef pair
  rw [fixed,ord] at p
  have ea := ZE.1.eq_of_same_members (π (j A)) (e A) fun a => (p a).trans (q a).symm
  have r := image_fseq_l ZN ZE π pi pf wn wp jw
  have s := image_fseq_l Z ZE e ei ef hw we words
  rw [fixed,ea] at r
  exact ⟨ea,ZE.1.eq_of_same_members _ _ fun x => (r x).trans (s x).symm⟩

include hw rank carrier image ei ef pi pf nat in
/-- 共有字母表上的有限词能双向回读，并保持其长度。 -/
theoremₛ ct_word_pair_l {k X} (kw : M.mem k ω) (eq : π (j X) = e X) :
    (∀ f, Fn0_d k X f → ∃ g, Fn0_d (j k) (j X) g ∧ e f = π g) ∧
    (∀ g, Fn0_d (j k) (j X) g → ∃ f, Fn0_d k X f ∧ e f = π g) := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  let ke := ZF.modelsKP ZE
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have wn : (N).IsOmega (j ω) := by transferₛ from hw via elem reading Formula.satisfies_isOmega_iff
  have wp := image_omega_kp_l π pi pf ZN ke wn
  have we := image_omega_kp_l e ei ef Z ke hw
  have ew := (image_member_l e ei ef).mpr kw
  have jw := (ct_image_mem_l zC carrier order generic image).mpr kw
  have pw := (image_member_l π pi pf).mpr jw
  constructor
  · intro f ff
    have fe := (fe_fn_image_l Z.1 ZE.1 e ei ef _ _ _).mp ff
    rw [← nat k kw,← eq] at fe
    obtain ⟨m,g,_,gf,mk,pg⟩ := image_finite_function_pull_l ZN ZE π pi pf wn wp pw (fn0_function_l ke fe)
    obtain rfl := pi mk
    exact ⟨g,fn0_of_function_l kn gf,pg.symm⟩
  · intro g gf
    have ge := (fe_fn_image_l ZN.1 ZE.1 π pi pf _ _ _).mp gf
    rw [nat k kw,eq] at ge
    obtain ⟨m,f,_,ff,mk,pg⟩ := image_finite_function_pull_l Z ZE e ei ef hw we ew (fn0_function_l ke ge)
    obtain rfl := ei mk
    exact ⟨f,fn0_of_function_l kp ff,pg⟩

include hw woodin rank carrier ei ef ground pi pf copies image fixed nat ms low fix in
/-- 分拆配对词后，实数坐标恰为常值像，序数坐标则由同一坍塌值对齐。 -/
theoremₛ ct_complement_node_l {Q T p p'}
    (hp : M.IsSetRelation I p) (hp' : (N).IsSetRelation (kp_pair_l (ZF.modelsKP ZN)) p')
    (eq : e p = π p') :
    Rq_complement_node_d ω D Q T U i θ J θ p ↔
    Rq_complement_node_d (j ω) (j D) (j Q) (j T) (j U) (j i) (j θ) (j J) (j θ) p' := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have digits {k s} (sf : Fn0_d k ω s) : Fn0_d (j k) (j ω) (j s) := by
    transferₛ from sf via elem using [Z.1,ZN.1] reading fn0_sat_l
  have zip {k s f g} (kw : M.mem k ω) (sf : Fn0_d k ω s)
      (ff : Fn0_d k θ f) (gf : Fn0_d (j k) (j θ) g) (eg : e f = π g) :
      Td_zip_d s f p ↔ Td_zip_d (j s) g p' := by
    have old := rq_zip_image_l Z ZE e ei ef (fn0_function_l kp sf).1.1 (fn0_function_l kp ff).1.1 hp
    have new := rq_zip_image_l ZN ZE π pi pf (fn0_function_l kn (digits sf)).1.1 (fn0_function_l kn gf).1.1 hp'
    rw [ct_digit_word_l zC hw rank carrier order generic e ei ef π pi pf image fixed nat
      ((hw.isOrdinal kp).transitive.memberSubset kw) (nat k kw) sf,
      ← eg,← eq] at new
    exact old.trans new.symm
  constructor
  · rintro ⟨k,kw,s,f,sf,ff,z,test⟩
    obtain ⟨g,gf,eg⟩ := (ct_word_pair_l zC hw rank carrier order generic e ei ef π pi pf image nat kw fix).1 f ff
    exact ⟨j k,(ct_image_mem_l zC carrier order generic image).mpr kw,j s,g,digits sf,gf,
      (zip kw sf ff gf eg).mp z,(ct_checks_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image nat ms low fix kw ff gf eg).mp test⟩
  · rintro ⟨k,kw,s,g,sf,gf,z,test⟩
    obtain ⟨k,kw₀,rfl⟩ := ct_nat_pull_l zC order generic e ef π pi pf nat (fun _ h => h) fixed kw
    obtain ⟨s₀,fs,es⟩ := (ct_word_pair_l zC hw rank carrier order generic e ei ef π pi pf image nat kw₀ fixed).2 s sf
    obtain ⟨f,ff,eg⟩ := (ct_word_pair_l zC hw rank carrier order generic e ei ef π pi pf image nat kw₀ fix).2 g gf
    have same := pi ((ct_digit_word_l zC hw rank carrier order generic e ei ef π pi pf image fixed nat
      ((hw.isOrdinal kp).transitive.memberSubset kw₀) (nat k kw₀) fs).trans es)
    subst s
    exact ⟨k,kw₀,s₀,f,fs,ff,(zip kw₀ fs ff gf eg).mpr z,
      (ct_checks_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image nat ms low fix kw₀ ff gf eg).mpr test⟩

private set_predicate Ct_nodes_d / ct_nodes_m (ω D Q T U i θ J F W) in M :=
  ⟪∀ p, p ∈ W ↔ p ∈ F ∧ Rq_complement_node_d(ω,D,Q,T,U,i,θ,J,θ,p)⟫

include hw woodin rank carrier ei ef ground pi pf copies image fixed nat ms low fix in
/-- 低塔固定用统一商表制成的整棵序数树。原测度树和它的支撑无需固定。 -/
theoremₛ ct_scale_fixed_l {Q T W} (nodes : ∀ p, M.mem p W ↔
    M.mem p F ∧ Rq_complement_node_d ω D Q T U i θ J θ p) : π (j W) = e W := by
  let J₀ := kp_pair_l (ZF.modelsKP ZN)
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have jw : Fseq_space_d J₀ (j ω) (j Y) (j F) := by
    transferₛ from ms.words via elem using [I,J₀,Z.1,ZN.1] reading fseq_space_sat_l
  have ns : Ct_nodes_d ω D Q T U i θ J F W := nodes
  have ns' : Ct_nodes_d (j ω) (j D) (j Q) (j T) (j U) (j i) (j θ) (j J) (j F) (j W) := by
    transferₛ from ns via elem using [Z.1,ZN.1] reading ct_nodes_sat_l
  have eq := (ct_words_fixed_l zC hw rank carrier order generic e ei ef π pi pf image fixed ms.pair ms.words fix).2
  have agree {p p'} (hp : M.mem p F) (hp' : (N).mem p' (j F)) (same : e p = π p') :
      M.mem p W ↔ (N).mem p' (j W) := by
    obtain ⟨_,_,f⟩ := (ms.words p).mp hp
    obtain ⟨_,_,g⟩ := (jw p').mp hp'
    rw [nodes,ns',and_iff_right hp,and_iff_right hp']
    exact ct_complement_node_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image fixed nat ms low fix f.1.1 g.1.1 same
  apply ZE.1.eq_of_same_members
  intro y
  constructor
  · intro hy
    obtain ⟨p',hp',rfl⟩ := (pf _ _).mp hy
    have pF := ((ns' p').mp hp').1
    have hf := (image_member_l π pi pf).mpr pF
    rw [eq] at hf
    obtain ⟨p,hp,ep⟩ := (ef _ _).mp hf
    exact (ef _ _).mpr ⟨p,(agree hp pF ep).mpr hp',ep⟩
  · intro hy
    obtain ⟨p,hp,rfl⟩ := (ef _ _).mp hy
    have pF := ((nodes p).mp hp).1
    have hf := (image_member_l e ei ef).mpr pF
    rw [← eq] at hf
    obtain ⟨p',hp',ep⟩ := (pf _ _).mp hf
    exact (pf _ _).mpr ⟨p',(agree pF hp' ep.symm).mp hp,ep⟩

end YesMetaZFC.SetTheory.Stationary
