import YesMetaZFC.SetTheory.Stationary.ComparisonClub
import YesMetaZFC.SetTheory.Stationary.QueryShell
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeCover
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseForcing
import YesMetaZFC.Model.SetTheory.Reflection.SkolemFinitary
open scoped YesMetaZFC.Tactic.Slim

/-! # 从好壳函数生成比较查询的正负树 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任意投影分支在一个对给定函数封闭的壳中实现同一实数。
    若原背景查询符号相反，这个壳本身就是被排除的坏壳。 -/
theoremₛ mq_branch_l {s : Bool}
    {c X R u S L T E K Wₛ U J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C Z₀ W Y a b c' d' l r F A₀ de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An Aq x f t₀ A}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (ω P Q σ a₀ : (smdl_structure_l I (R := R) src.1.2.1).Domain) (cert : Zc_model_d I ω.val c X R)
    (hw : M.IsOmega ω.val)
    (O : Cond_order_d (smdl_structure_l I (R := R) src.1.2.1) P Q P)
    (name : Name_d (smdl_structure_l I (R := R) src.1.2.1) P σ)
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Wₛ U J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val Q.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z₀ W Y a b c' d' l r F A₀)
    (link : Nr_link_d Z joint Q.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (tree : Qs_tree_d Z (mq_root_m s) link.tree σ.val a₀.val Aq)
    (params : Jt_params_d ω.val X P.val Q.val C)
    (σC : ∃ i, Rd_entry_d i σ.val C) (aC : ∃ i, Rd_entry_d i a₀.val C)
    (label : M.mem t₀ T)
    (op : ∀ v p y, I.Codes p t₀ v → (Rd_entry_d p y K ↔ Rd_entry_d v y f))
    (good : ∀ N, Fs_closed_d I ω.val f N → ¬ Mq_bad_d Z ω.val X P.val Q.val a₀.val A N)
    (projected : Tp_projection_d I ω.val ω.val Yn Fn Aq x) :
    if s then Mq_query_d Z ω.val A x else ¬ Mq_query_d Z ω.val A x := by
  obtain ⟨N,cN,H,B,π,j,cB,RB,P',Q',G,fx,hN,count,fs,collapse,constants,hwB,σ',a',τ',b',p',
    aπ,hb,hp,O₀,n₀,force,named⟩ := qs_projected_shell_l Z (mq_root_closed_l s)
    src tr ω P Q σ a₀ cert hw O name sh gn joint link tree params σC aC label op projected
  obtain ⟨_,_,wπ,_⟩ := collapse.numbers_l Z hw src tr
  let D := smdl_structure_l I (R := RB) collapse.model.1.2.1
  let native := ZFC.models_zf_l (collapse.theory.native_l I Z hw)
  let p : D.Domain := ⟨P',(collapse.collapse.function.bound_l collapse.conditions).2⟩
  let q : D.Domain := ⟨Q',(collapse.collapse.function.bound_l collapse.order).2⟩
  let w : D.Domain := ⟨ω.val,hwB⟩
  have claim := mq_claim_l Z collapse.model collapse.transitive native w a' p q b' τ' σ' p'
    O₀ collapse.generic hb hp n₀ named s force
  have no : ¬ Mq_counter_d Z B P' Q' ω.val a'.val A := fun wrong =>
    good N fs ⟨hN,count,B,π,ω.val,P',Q',a'.val,⟨collapse.transitive,collapse.collapse⟩,
      wπ,collapse.conditions,collapse.order,aπ,wrong⟩
  cases s
  · exact fun yes => no ⟨G,x,collapse.generic,fx,.inr ⟨claim,yes⟩⟩
  · exact Classical.byContradiction fun neg => no ⟨G,x,collapse.generic,fx,.inl ⟨claim,neg⟩⟩

/-- 把地面的逐分支正确性和新实数的名字覆盖分别送入逐坐标树判据。 -/
theoremₛ mq_signed_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω P Q A X c R a V δ χ T f D}
    (src₀ : Mq_source_d Z ω P Q A X c R a V)
    (col : Fseq_space_d I ω δ P)
    (order : ∀ r t, Entry_d M r t Q ↔ M.mem r P ∧ M.mem t P ∧ M.MemberSubset t r)
    (above : M.mem ω χ) (reg : M.IsRegularCardinal I χ) (hered : H_d I χ V)
    (fseq : Fseq_space_d I ω X T) (fn : M.IsSetFunctionFromTo I f T X)
    (good : ∀ N, Fs_closed_d I ω f N → ¬ Mq_bad_d Z ω X P Q a A N)
    (read : ∀ x, Fn0_d ω ω x → (M.mem x D ↔ Mq_query_d Z ω A x)) :
    Tc_stage_d I ω δ D := by
  have hw := src₀.clock
  have src := src₀.model
  have tr := src₀.trans
  have cert := src₀.theory
  have wx := src₀.small _ src₀.numbers
  let N := smdl_structure_l I (R := R) src.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  let p : N.Domain := ⟨P,src₀.small _ src₀.conditions⟩
  let q : N.Domain := ⟨Q,src₀.small _ src₀.relation⟩
  let w : N.Domain := ⟨ω,wx⟩
  let b : N.Domain := ⟨a,src₀.parameter⟩
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have nf := smem_full_l I src tr
  have O₀ : Cond_order_d N p q p := image_cond_order_reflect_l (ZF.modelsKP native) Z.1 Subtype.val ni nf src₀.order
  obtainₛ σ, empty := ⟪∅[N]⟫
  have name := name_empty_l N (KP.exists_pair (ZF.modelsKP native)) p σ empty
  obtain ⟨u,C,S,L,E,K,ssk⟩ := ssk_exists_l I CM hw c src.1.2.1
  have eq : T = S := Z.1.eq_of_same_members T S (fun x => (fseq x).trans (ssk.params x).symm)
  obtain ⟨K',label,ssk',tL,op⟩ := ssk.reserve_l CM hw src.1 (eq ▸ fn)
  obtain ⟨Wₛ,D₀,J₀,Ys,ds,hs,Fs,As,sh⟩ := ssk'.tree_l Z hw src.1
  obtain ⟨Zg,Yg,dg,hg,lg,rg,Fg,Ag,gn⟩ := gn_tree_exists_l Z hw X P Q
  obtain ⟨B,fb,_⟩ := ZF.exists_constantFunction Z I (source := ω) wx
  obtain ⟨C₀,params,_,σC,aC,_,Z₀,W,Y₀,β,d,e,h,l,r,F₀,A₀,joint,
    de,df,Zn,Wn,H,an,bn,cn,dn,ln,rn,Y,dx,dh,F,An,link,positive,negative,pos,neg⟩ :=
    qs_context_l Z mq_root_closed_l hw sh gn p.property q.property wx σ.property b.property
      (fn0_of_function_l (ZF.modelsKP Z) fb)
  have sound (s : Bool) (U : M.Domain) (tree : Qs_tree_d Z (mq_root_m s) link.tree σ.val b.val U) (x : M.Domain)
      (hx : Tp_projection_d I ω ω Y F U x) :=
    mq_branch_l CM src tr w p q σ b cert hw O₀ name sh gn joint link tree params σC aC tL op good hx
  refine ⟨H,Y,F,positive,negative,⟨link.tree.letters.product,link.tree.sequences,pos.tree,neg.tree⟩,
    fun x hx => (read x (fn0_of_function_l (ZF.modelsKP Z) (hx.elim fun _ h => h.2.2.1))).mpr
      (sound true positive pos x hx),
    fun x hx yes => sound false negative neg x hx
      ((read x (fn0_of_function_l (ZF.modelsKP Z) (hx.elim fun _ h => h.2.2.1))).mp yes),
    tc_force_generic_l CM s onto col order ?_⟩
  intro G gen j _ _ ground
  have cover := qs_signed_extension_cover_l CM mq_root_closed_l rfl src tr w p q σ b hw cert
    reg above hered src₀.small src₀.conditions O₀ name sh gn joint link params pos neg gen j ground
  exact fun x fx => cover x (fn0_of_function_l (ZF.modelsKP (preserves_zf_l src₀.order Z gen)) fx)

end YesMetaZFC.SetTheory.Stationary
