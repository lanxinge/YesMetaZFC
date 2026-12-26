import YesMetaZFC.Model.Forcing.Order.QueryContext
import YesMetaZFC.SetTheory.Stationary.BadShell
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection
open scoped YesMetaZFC.Tactic.Slim

/-! # 由任意带符号根的投影分支解出同一个可数壳

sharp 查询与最左分支查询使用同一份分支解码、闭包和力迫判定。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ qs_projected_shell_l {φ : Formula 1 4} (hc : φ.FreeClosed)
    {c X R u S L T E K Wₛ U J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C Z₀ W Y a b c' d' l r F A₀ de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An Aq x f t₀}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (ω P Q σ a₀ : (smdl_structure_l I (R := R) src.1.2.1).Domain) (cert : Zc_model_d I ω.val c X R)
    (hw : M.IsOmega ω.val)
    (O : Cond_order_d (smdl_structure_l I (R := R) src.1.2.1) P Q P)
    (name : Name_d (smdl_structure_l I (R := R) src.1.2.1) P σ)
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Wₛ U J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val Q.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z₀ W Y a b c' d' l r F A₀)
    (link : Nr_link_d Z joint Q.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (tree : Qs_tree_d Z φ link.tree σ.val a₀.val Aq)
    (params : Jt_params_d ω.val X P.val Q.val C)
    (σC : ∃ i, Rd_entry_d i σ.val C) (aC : ∃ i, Rd_entry_d i a₀.val C)
    (label : M.mem t₀ T)
    (op : ∀ v p y, I.Codes p t₀ v → (Rd_entry_d p y K ↔ Rd_entry_d v y f))
    (projected : Tp_projection_d I ω.val ω.val Yn Fn Aq x) :
    ∃ N cN H B π j cB RB P' Q' G,
      Fn0_d ω.val ω.val x ∧ Bh_elem_d I ω.val X N ∧
      M.CardinalLessOrEqual I N ω.val ∧ Fs_closed_d I ω.val f N ∧
      ∃ collapse : Gh_collapse_d Z ω.val c X N cN P.val Q.val H B π j cB RB P' Q' G,
        (∀ i z, Entry_d M i z C → ∃ z', Rd_entry_d z z' π ∧ Rd_entry_d z' z j) ∧
        let D := smdl_structure_l I (R := RB) collapse.model.1.2.1
        let native := ZFC.models_zf_l (collapse.theory.native_l I Z hw)
        let p : D.Domain := ⟨P',(collapse.collapse.function.bound_l collapse.conditions).2⟩
        let q : D.Domain := ⟨Q',(collapse.collapse.function.bound_l collapse.order).2⟩
        ∃ hwB : M.mem ω.val B, ∃ σ' a' τ' b' p' : D.Domain,
          Rd_entry_d a₀.val a'.val π ∧ M.mem b'.val G ∧ M.mem p'.val G ∧
          Cond_order_d D p q p ∧ Name_d D p σ' ∧ Qs_force_d φ p q σ' ⟨ω.val,hwB⟩ a' τ' b' p' ∧
          Fn_value_d native Subtype.val p q p ⟨ω.val,hwB⟩ τ' (fun p => M.mem p.val G) x := by
  haveₛ⟨q,fq,branch,proj⟩ := projected
  haveₛ⟨x',h,t,z,q₀,u₀,v,w,N,cN,RN,H,B,π,j,cB,RB,P',Q',G,fx,cols,_,_,hull,count,closed,collapse,
    constants,hwB,σ',a',τ',b',p',σπ,aπ,hb,hp,force,named⟩ :=
    tree.sound_l Z hc src tr ω P Q σ a₀ hw cert O sh gn joint link params σC aC fq branch
  have col : Fseq_recode_d I dx q x := by
    refine ⟨proj.1.1.1,fun i y => ?_⟩
    constructor
    · intro edge
      haveₛ⟨v,p,iv,pair⟩ := (proj.2 i y).mp edge
      exact ⟨v,iv,(link.tree.letters.read v y p (by chaseₛ) pair).1⟩
    · rintro ⟨v,iv,vy⟩
      chaseₛ as vY : M.mem v Yn
      haveₛ⟨a,_,p,_,pair⟩ := (link.tree.letters.product v).mp vY
      have eq := link.tree.letters.query.1.2 v y a vy (link.tree.letters.read v a p vY pair).1
      subst a
      balance [proj.2]
  have eq := cols.query.unique_l I Z.1 col
  subst x'
  have fs : Fs_closed_d I ω.val f N := fun n v y hn fv vy => by
    haveₛ⟨p,pair⟩ := I.total t₀ v
    exact closed y ⟨n,v,t₀,p,hn,fv,label,pair,(op v p y pair).mpr vy⟩
  let N₀ := smdl_structure_l I (R := RB) collapse.model.1.2.1
  let native := ZFC.models_zf_l (collapse.theory.native_l I Z hw)
  let P₀ : N₀.Domain := ⟨P',(collapse.collapse.function.bound_l collapse.conditions).2⟩
  let Q₀ : N₀.Domain := ⟨Q',(collapse.collapse.function.bound_l collapse.order).2⟩
  haveₛ⟨g,elem,values⟩ := collapse.embedding.project_l I Z hw collapse.model.1 src.1
  have point (z : N₀.Domain) (y : M.Domain) (edge : Rd_entry_d y z.val π) : (g z).val = y :=
    collapse.embedding.1.1.1.2 _ _ _ (values z) ((collapse.inverse_entries y z.val).mpr edge)
  have pEq : g P₀ = P := Subtype.ext (point P₀ P.val collapse.conditions)
  have qEq : g Q₀ = Q := Subtype.ext (point Q₀ Q.val collapse.order)
  have sEq : g σ' = σ := Subtype.ext (point σ' σ.val σπ)
  let η := envₛ[P₀, Q₀, P₀]
  have ext := (ZFC.models_zf_l (cert.native_l I Z hw)).1
  have O₀ : Cond_order_d N₀ P₀ Q₀ P₀ := by
    apply (cond_order_sat_l native.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    apply (elem (cond_order_m (.bound 0) (.bound 1) (.bound 2)) (by closedₛ) η).mpr
    apply (cond_order_sat_l ext (image_env_l g η) (.bound 0) (.bound 1) (.bound 2)).mpr
    change Cond_order_d _ (g P₀) (g Q₀) (g P₀)
    simpa only [pEq,qEq] using O
  have n₀ : Name_d N₀ P₀ σ' :=
    (em_name_l native.1 ext g elem).mpr (by simpa only [pEq,sEq] using name)
  have hN : Bh_elem_d I ω.val X N := ⟨c,R,cN,RN,src,hull.submodel,hull.elementary⟩
  exact ⟨N,cN,H,B,π,j,cB,RB,P',Q',G,fx,hN,count,fs,collapse,constants,hwB,σ',a',τ',b',p',
    aπ,hb,hp,O₀,n₀,force,named⟩

end YesMetaZFC.SetTheory.Stationary
