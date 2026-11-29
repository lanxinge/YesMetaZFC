import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeRoot
import YesMetaZFC.Model.SetTheory.Relations.RankImage
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection

/-! # 每条带符号分支的同一好壳及地面投影 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 司寇伦树的闭包图已登记好壳函数。沿分支塌缩同时读出
    固定的低秩段、原泛型和查询实数，随后应用同一好壳的正负根判定。 -/
theorem cr_tree_sound_l {s : Bool}
    {c X R u S L T E K Wₛ U J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C Z₀ W Y a b c' d' l r F A₀
      de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An Aq x χ V D A α f t₀ : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (ω P Q σ a₀ : (smdl_structure_l I (R := R) src.1.2.1).Domain) (cert : Zc_model_d I ω.val c X R)
    (hw : M.IsOmega ω.val) (ba : Baire_d I ω.val A) (sharp : Cr_sharp_club_d Z ω.val A α D)
    (rel : Vr_d X χ V) (pV : M.mem P.val V) (qV : M.mem Q.val V)
    (ν : M.Domain) (Vν : M.Domain) (ord : M.IsCardinal I ν) (ων : M.mem ω.val ν) (rank : V_d I ν Vν)
    (acc : ∀ y, M.mem y Vν → Acc M.mem y)
    (O : Cond_order_d (smdl_structure_l I (R := R) src.1.2.1) P Q P)
    (name : Name_d (smdl_structure_l I (R := R) src.1.2.1) P σ)
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Wₛ U J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val Q.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z₀ W Y a b c' d' l r F A₀)
    (link : Nr_link_d Z joint Q.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (tree : Qs_tree_d Z (cr_tree_root_m s) link.tree σ.val a₀.val Aq)
    (params : Jt_params_d ω.val X P.val Q.val C)
    (χC : ∃ i, Rd_entry_d i χ C) (vC : ∃ i, Rd_entry_d i V C)
    (σC : ∃ i, Rd_entry_d i σ.val C) (aC : ∃ i, Rd_entry_d i a₀.val C)
    (label : M.mem t₀ T)
    (op : ∀ v p y, (kp_pair_l (ZF.modelsKP Z)).Codes p t₀ v → (Rd_entry_d p y K ↔ Rd_entry_d v y f))
    (good : ∀ N, Fs_closed_d I ω.val f N → ¬ Cr_bad_shell_d I ω.val χ a₀.val X D N)
    (projected : Tp_projection_d I ω.val ω.val Yn Fn Aq x) :
    if s then ∃ z, Rc_read_d I ω.val x z ∧ M.mem z D
    else ¬ ∃ z, Rc_read_d I ω.val x z ∧ M.mem z D := by
  obtain ⟨q,fq,branch,proj⟩ := projected
  obtain ⟨x',h,t,z,q₀,u₀,v,w,N,cN,RN,H,B,π,j,cB,RB,P',Q',G,fx,cols,_,_,hull,count,closed,collapse,
    constants,hwB,σ',a',τ',b',p',σπ,aπ,hb,hp,force,named⟩ :=
    tree.sound_l Z (cr_tree_root_closed_l s) src tr ω P Q σ a₀ hw cert O sh gn joint link params σC aC fq branch
  have col : Fseq_recode_d I dx q x := by
    refine ⟨proj.1.1.1,fun i y => ?_⟩
    constructor
    · intro edge
      obtain ⟨v,p,iv,pair⟩ := (proj.2 i y).mp edge
      exact ⟨v,iv,(link.tree.letters.read v y p (fq.output_mem_of_pairMember iv) pair).1⟩
    · rintro ⟨v,iv,vy⟩
      have vY := fq.output_mem_of_pairMember iv
      obtain ⟨a,_,p,_,pair⟩ := (link.tree.letters.product v).mp vY
      have eq := link.tree.letters.query.1.2 v y a vy (link.tree.letters.read v a p vY pair).1
      subst a
      exact (proj.2 i y).mpr ⟨v,p,iv,pair⟩
  have eq := cols.query.unique_l I Z.1 col
  subst x'
  have contains {a : M.Domain} (h : ∃ i, Rd_entry_d i a C) : ∃ a', Rd_entry_d a a' π ∧ Rd_entry_d a' a j := by
    obtain ⟨i,ia⟩ := h
    exact constants i a ia
  obtain ⟨κ,χπ,κj⟩ := contains χC
  obtain ⟨V',vπ,vj⟩ := contains vC
  obtain ⟨_,_,wπ,_⟩ := collapse.numbers_l Z hw src tr
  have fs : Fs_closed_d I ω.val f N := fun n v y hn fv vy => by
    obtain ⟨p,pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total t₀ v
    exact closed y ⟨n,v,t₀,p,hn,fv,label,pair,(op v p y pair).mpr vy⟩
  have Vx := hull.submodel.subset V (collapse.collapse.function.bound_l vπ).1
  have χx := hull.submodel.subset χ (collapse.collapse.function.bound_l χπ).1
  have v'B := (collapse.collapse.function.bound_l vπ).2
  have κB := (collapse.collapse.function.bound_l χπ).2
  have raw := (rr_rank_mem_l I (ZF.modelsKP Z) src tr χx Vx).mpr rel
  have moved := ((rr_rank_truth_l I).mp raw).pull_l I Z hw collapse.model.1 src.1 collapse.embedding
    (v := Fin.cases V' (fun _ : Fin 1 => κ)) (by simp -implicitDefEqProofs) (Fin.cases vj (fun _ => κj))
  have rel' := (rr_rank_mem_l I (ZF.modelsKP Z) collapse.model collapse.transitive κB v'B).mp
    ((rr_rank_truth_l I).mpr moved)
  obtain ⟨L,rank'⟩ := ZF.v_exists_l I Z (rel'.ordinal_l v'B)
  have low := rel'.subset_l Z collapse.transitive v'B rank'
  have pL := low P' ((collapse.collapse.member P.val V P' V' collapse.conditions vπ).mp pV)
  have qL := low Q' ((collapse.collapse.member Q.val V Q' V' collapse.order vπ).mp qV)
  have accB : Acc M.mem B := .intro _ (fun y hy => acc y
    (ZF.rk_transitive_bound_l I Z collapse.transitive ord ων collapse.countable rank y hy))
  let N₀ := smdl_structure_l I (R := RB) collapse.model.1.2.1
  let native := ZFC.models_zf_l (collapse.theory.native_l I Z hw)
  let P₀ : N₀.Domain := ⟨P',(collapse.collapse.function.bound_l collapse.conditions).2⟩
  let Q₀ : N₀.Domain := ⟨Q',(collapse.collapse.function.bound_l collapse.order).2⟩
  let w : N₀.Domain := ⟨ω.val,hwB⟩
  obtain ⟨g,elem,values⟩ := collapse.embedding.project_l I Z hw collapse.model.1 src.1
  have point (z : N₀.Domain) (y : M.Domain) (edge : Rd_entry_d y z.val π) : (g z).val = y :=
    collapse.embedding.1.1.1.2 _ _ _ (values z) ((collapse.inverse_entries y z.val).mpr edge)
  have pEq : g P₀ = P := Subtype.ext (point P₀ P.val collapse.conditions)
  have qEq : g Q₀ = Q := Subtype.ext (point Q₀ Q.val collapse.order)
  have sEq : g σ' = σ := Subtype.ext (point σ' σ.val σπ)
  let η : Env N₀ 3 := ⟨Fin.cases P₀ (Fin.cases Q₀ (fun _ => P₀)),fun _ => P₀⟩
  have ext := (ZFC.models_zf_l (cert.native_l I Z hw)).1
  have O₀ : Cond_order_d N₀ P₀ Q₀ P₀ := by
    apply (cond_order_sat_l native.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    apply (elem (cond_order_m (.bound 0) (.bound 1) (.bound 2)) (by simp -implicitDefEqProofs) η).mpr
    apply (cond_order_sat_l ext (image_env_l g η) (.bound 0) (.bound 1) (.bound 2)).mpr
    change Cond_order_d _ (g P₀) (g Q₀) (g P₀)
    simpa only [pEq,qEq] using O
  have n₀ : Name_d N₀ P₀ σ' :=
    (em_name_l native.1 ext g elem).mpr (by simpa only [pEq,sEq] using name)
  have hN : Bh_elem_d I ω.val X N := ⟨c,R,cN,RN,src,hull.submodel,hull.elementary⟩
  have wN := (collapse.collapse.function.bound_l wπ).1
  have χN := (collapse.collapse.function.bound_l χπ).1
  have aN := (collapse.collapse.function.bound_l aπ).1
  exact cr_good_shell_root_l CM hw ba sharp (good N fs) hN count wN χN aN collapse.transitive
    collapse.collapse accB collapse.model rank' χπ fx native w a' P₀ Q₀ σ' τ' b' p'
    rfl wπ aπ pL qL O₀ collapse.generic hb hp n₀ named s force

end YesMetaZFC.SetTheory.Stationary
