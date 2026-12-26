import YesMetaZFC.Model.Forcing.Ground.BaireTopology
import YesMetaZFC.Model.Forcing.Names.BaireReading
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Internal.RealTrace
open scoped YesMetaZFC.Tactic.Slim

/-! # 从传递源返回累积层的泛 Baire 解释

原像模型可能有非标准自然数。固定各个自然数后，成员满映射下的有限函数
原像定理给出每个有限前缀的实际原像，返回图把这些前缀逐个固定。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {c X S d Y T θ η : M.Domain}
  (src : Smem_d I c X S) (tx : M.TransitiveSet X) (tgt : Smem_d I d Y T) (rank : V_d I θ Y)
local_alias "L" => smdl_structure_l I (R := S) (And.left (And.right (And.left src)))
local_alias "V" => smdl_structure_l I (R := T) (And.left (And.right (And.left tgt)))
variable (hL : (L).Models ZF) (hV : (V).Models ZF)
  {ω : (L).Domain} (hw : M.IsOmega ω.val)
  (map : Smap_d I ω.val c d X Y η)
  (e : (L).Domain → (V).Domain) (pe : Pe_d e)
  (row : ∀ a, Rd_entry_d a.val (e a).val η)
include tx rank hw map row

theoremₛ ap_omega_l : (e ω).val = ω.val :=
  map.1.1.1.2 _ _ _ (row ω) (map.omega_l I Z hw tx (v_transitive_l I rank) src tgt ω.property)

theoremₛ ap_nat_l (n : (L).Domain) (hn : (L).mem n ω) : (e n).val = n.val :=
  map.1.1.1.2 _ _ _ (row n) (map.natural_l Z hw tx (v_transitive_l I rank) src tgt ω.property
    n.val ((smem_member_l I src.1 src.2 n ω).mp hn))

theoremₛ ap_finite_l (n s : (L).Domain) (hn : (L).mem n ω) (fs : Fn0_d n ω s) : (e s).val = s.val := by
  have ty := v_transitive_l I rank
  have fixed := map.natural_l Z hw tx ty src tgt ω.property
  have hn' := (smem_member_l I src.1 src.2 n ω).mp hn
  have fn := (smem_fn0_l I Z.1 src tx n ω s).mp fs
  exact map.1.1.1.2 _ _ _ (row s) (map.fixed_function_l Z hw tx ty src tgt (fixed n.val hn')
    (fun i hi => fixed i (hw.transitive (ZF.modelsKP Z) n.val hn' i hi)) ω.property s.property fn
    (fun _ y edge => fixed y (fn.bound_l edge).2))

include hL hV pe

theoremₛ ap_return_l {P R : (L).Domain} (clock : (L).IsOmega ω) (O : Cond_order_d L P R P)
    (G : M.Domain) (g : Generic_d L P R P (fun p => M.mem p.val G)) :
    ∃ K, Ap_return_d e ω P R (fun p => M.mem p.val G) K := by
  have ty := v_transitive_l I rank
  have vf := smem_full_l I tgt ty
  have vi : Function.Injective (Subtype.val : (V).Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have li : Function.Injective (Subtype.val : (L).Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have ew := ap_omega_l Z src tx tgt rank hw map e row
  let Q := (e P).val
  let U := (e R).val
  letₛ H := ⟪q ∈ Q | ∃ p ∈ G, ∃ b, Rd_entry_d(p, b, η) ∧ Rd_entry_d(b, q, U)⟫
  let K : (V).Domain := ⟨H,v_subset_mem_l I rank (e P).property (fun q hq => ((hH q).mp hq).1)⟩
  refine ⟨K,pe,O,g,?_,?_,?_⟩
  · intro n hn
    have nω : M.mem n.val ω.val := ew ▸ (smem_member_l I tgt.1 tgt.2 n (e ω)).mp hn
    obtain ⟨a,ha,eq⟩ := (smem_full_l I src tx ω n.val).mp nω
    exact ⟨a,ha,Subtype.ext ((ap_nat_l Z src tx tgt rank hw map e row a ha).trans eq)⟩
  · intro n s hn fs
    have fn := (smem_fn0_l I Z.1 tgt ty (e n) (e ω) s).mp fs
    rw [ew,ap_nat_l Z src tx tgt rank hw map e row n hn] at fn
    obtain ⟨k,t,_,ft,eq,et⟩ := image_finite_function_pull_l hL Z Subtype.val li
      (smem_full_l I src tx) clock hw ((smem_member_l I src.1 src.2 n ω).mp hn)
      (fn0_function_l (ZF.modelsKP Z) fn)
    have eq' : k = n := li eq
    subst k
    have ft' := fn0_of_function_l (ZF.modelsKP hL) ft
    exact ⟨t,ft',Subtype.ext ((ap_finite_l Z src tx tgt rank hw map e row n t hn ft').trans et)⟩
  · intro q
    have rel := image_entry_iff_l Subtype.val vi vf (KP.exists_pair (ZF.modelsKP hV)) Z.1
    rw [smem_member_l I tgt.1 tgt.2 q K,smem_member_l I tgt.1 tgt.2 q (e P)]
    refine (hH q.val).trans (and_congr_right fun _ => ⟨?_,?_⟩)
    · rintro ⟨p,hp,b,pb,bq⟩
      let a : (L).Domain := ⟨p,map.1.1.input_mem_of_pairMember pb⟩
      have eq : (e a).val = b := map.1.1.1.2 _ _ _ (row a) pb
      exact ⟨a,hp,(rel (e a) q (e R)).mpr (eq.symm ▸ bq)⟩
    · rintro ⟨a,ha,aq⟩
      exact ⟨a.val,ha,(e a).val,row a,(rel (e a) q (e R)).mp aq⟩

/-- 泛型像的上闭包识别谓词截口。j 可取恒等嵌入，也可取正规测度尾迭代
在原传递模型上的逐点固定嵌入。 -/
theoremₛ ap_background_image_l {N : Structure.{v}} (hN : N.Models ZF)
    {B σ : M.Domain} {P R A r α : (L).Domain}
    (top : Ds_baire_top_d I ω.val B σ) (ub : Ub_top_d Z ω.val B σ (e A).val)
    (clock : (L).IsOmega ω) (O : Cond_order_d L P R P) (nr : Name_d L P r)
    (name : Ap_name_d ω A P R r α)
    (j : (L).Domain → N.Domain) (pj : Pe_d j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ b, (L).mem b a ∧ j b = y)
    (G : M.Domain) {H} (gen : Generic_d N (j P) (j R) (j P) H)
    (pull : ∀ p, M.mem p.val G ↔ H (j p))
    {D W : (extension_l N hN (j P) (j R) (j P) H).Domain}
    (base : Qval_d N (j P) (j R) (j P) H (j r) D)
    (value : Qval_d N (j P) (j R) (j P) H (j α) W)
    (f : (extension_l N hN (j P) (j R) (j P) H).Domain → M.Domain)
    (fi : Function.Injective f)
    (ff : ∀ a x, M.mem x (f a) ↔ ∃ b, (extension_l N hN (j P) (j R) (j P) H).mem b a ∧ f b = x)
    (fixed : ∀ a z, Gval_d N (j P) (j R) (j P) H (j a) z → f z = a.val)
    (real : ∀ x, M.mem x (f D) → Fn0_d ω.val ω.val x) :
    ∀ x, M.mem x (f W) ↔ M.mem x (f D) ∧ M.mem x (e A).val := by
  let E := extension_l N hN (j P) (j R) (j P) H
  have g : Generic_d L P R P (fun p => M.mem p.val G) := by
    have eq : (fun p : (L).Domain => M.mem p.val G) = (fun p => H (j p)) := funext fun p => propext (pull p)
    rw [eq]
    exact generic_restrict_full_l hL.1 hN.1 j pj full gen
  obtain ⟨K,ret⟩ := ap_return_l Z src tx tgt rank hL hV hw map e pe row clock O G g
  have vf := smem_full_l I tgt (v_transitive_l I rank)
  have vi : Function.Injective (Subtype.val : (V).Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have sub (a : (V).Domain) (y) (h : M.MemberSubset y a.val) : ∃ b : (V).Domain, b.val = y :=
    ⟨⟨y,v_subset_mem_l I rank a.property h⟩,rfl⟩
  have ew := ap_omega_l Z src tx tgt rank hw map e row
  have clock' : (V).IsOmega (e ω) := by
    transferₛ from clock via pe reading Formula.satisfies_isOmega_iff
  obtain ⟨_,_,top',ub'⟩ := ub_baire_pull_l hV Z Subtype.val vi vf sub (A := e A)
    (B := B) (τ := σ) clock' (ew.symm ▸ top) (ew.symm ▸ ub)
  have decide := ap_decide_l hV top' ub' (em_order_l hL.1 hV.1 e pe O)
  have moved : Ap_name_d (j ω) (j A) (j P) (j R) (j r) (j α) := by
    transferₛ from name via pj using [hL.1,hN.1] reading ap_name_sat_l
  have O' := em_order_l hL.1 hN.1 j pj O
  have part := moved.subset_l hN O' gen base value
  have atPoint (y : E.Domain) (hy : E.mem y D) : E.mem y W ↔ M.mem (f y) (e A).val := by
    have fy : Fn0_d (e ω).val (e ω).val (f y) := ew.symm ▸ real _ ((ff _ _).mpr ⟨y,hy,rfl⟩)
    obtain ⟨z,hz,eq⟩ := image_fn_pull_l hV Z Subtype.val vi vf sub fy
    have point : M.mem (f y) (e A).val ↔ (V).mem z (e A) := by
      rw [← eq]
      exact (smem_member_l I tgt.1 tgt.2 z (e A)).symm
    refine (ret.value_l hL hV hN j pj full gen pull decide name nr base value hy hz ?_).trans point.symm
    intro n s hn fs
    obtain ⟨b,hb⟩ := gen.inhabited
    obtain ⟨k,ck,_⟩ := check_map_l O' hN gen hb
    have ground := (gval_check_map_l O' hN gen hb k ck (j s) (k (j s))).mpr rfl
    refine ⟨_,ground,(image_subset_iff_l Subtype.val vi vf).symm.trans ?_⟩
    rw [ap_finite_l Z src tx tgt rank hw map e row n s hn fs,eq,← fixed s _ ground]
    exact image_subset_iff_l f fi ff
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := (ff W x).mp hx
    exact ⟨(ff D _).mpr ⟨y,part y hy,rfl⟩,(atPoint y (part y hy)).mp hy⟩
  · rintro ⟨hx,ha⟩
    obtain ⟨y,hy,rfl⟩ := (ff D x).mp hx
    exact (ff W _).mpr ⟨y,(atPoint y hy).mpr ha,rfl⟩

end YesMetaZFC.SetTheory.Internal
