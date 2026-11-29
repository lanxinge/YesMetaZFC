import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeSound
import YesMetaZFC.SetTheory.Stationary.CountableSharpGenericHull
import YesMetaZFC.Model.SetTheory.Reflection.SkolemFinitary
import YesMetaZFC.Model.Forcing.Ground.LocalExtension
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.Stationary.CountableSharpGoodClubInstance
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBoundedSequence

/-! # 指定小力迫的实际初始正负树 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从地面的好壳函数直接构造实际初始树。原投影逐码正确，
    在每个指定小力迫的泛型商中，规范像的两个投影互斥且覆盖全部实数。
    原实数的分支沿截面秩反射回地面。 -/
theorem cr_initial_signed_l {ω χ α₀ X c R V D A α f T ν Vν P Q θ Uθ : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (cert : Zc_model_d I ω c X R) (wx : M.mem ω X) (χx : M.mem χ X) (ax : M.mem α₀ X)
    (above : M.mem ω χ) (reg : M.IsRegularCardinal I χ) (str : M.IsStrongLimitCardinal I χ)
    (rV : V_d I χ V) (sub : M.MemberSubset V X) (vX : M.mem V X) (rel : Vr_d X χ V)
    (limθ : M.IsLimitOrdinal θ) (rθ : V_d I θ Uθ) (xθ : M.mem X Uθ)
    (ord : M.IsCardinal I ν) (ων : M.mem ω ν) (rank : V_d I ν Vν) (hν : Acc M.mem ν)
    (fseq : Fseq_space_d I ω X T) (fn : M.IsSetFunctionFromTo I f T X)
    (ba : Baire_d I ω A) (sharp : Cr_sharp_club_d Z ω A α D)
    (good : ∀ N, Fs_closed_d I ω f N → ¬ Cr_bad_shell_d I ω χ α₀ X D N)
    (pV : M.mem P V) (qV : M.mem Q V) (O : Cond_order_d M P Q P)
    (valid : ∃ b, M.mem b P ∧ b ≠ P) :
    ∃ H Y F positive negative, M.IsCartesianProduct I Y ω H ∧ Fseq_space_d I ω Y F ∧
      Tree_d F positive ∧ Tree_d F negative ∧
      M.mem H Uθ ∧ M.mem Y Uθ ∧ M.mem F Uθ ∧ M.mem positive Uθ ∧ M.mem negative Uθ ∧
      Cr_force_cover_d P Q ω Y F positive negative ∧
      (∀ x, Tp_projection_d I ω ω Y F positive x → ∃ y, Rc_read_d I ω x y ∧ M.mem y D) ∧
      (∀ x, Tp_projection_d I ω ω Y F negative x → ¬ ∃ y, Rc_read_d I ω x y ∧ M.mem y D) ∧
      (∀ x, Fn0_d ω ω x →
        (Tp_projection_d I ω ω Y F positive x ↔ ∃ y, Rc_read_d I ω x y ∧ M.mem y D) ∧
        (Tp_projection_d I ω ω Y F negative x ↔ ¬ ∃ y, Rc_read_d I ω x y ∧ M.mem y D)) ∧
      ∀ {G : M.Domain → Prop} (gen : Generic_d M P Q P G),
        let W := extension_l M Z P Q P G
        let ZW := preserves_zf_l O Z gen
        let J := kp_pair_l (ZF.modelsKP ZW)
        ∃ j : M.Domain → W.Domain, (∀ a, Gval_d M P Q P G a (j a)) ∧
          (∀ x : W.Domain, Fn0_d (j ω) (j ω) x →
            Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j positive) x ∨
            Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j negative) x) ∧
          (∀ x : W.Domain, Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j positive) x →
            ¬ Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j negative) x) := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  let p : N.Domain := ⟨P,sub P pV⟩
  let q : N.Domain := ⟨Q,sub Q qV⟩
  let w : N.Domain := ⟨ω,wx⟩
  let a : N.Domain := ⟨α₀,ax⟩
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have nf := smem_full_l I src tr
  have O₀ : Cond_order_d N p q p := image_cond_order_reflect_l (ZF.modelsKP native) Z.1 Subtype.val ni nf O
  obtain ⟨σ,empty⟩ := KP.exists_empty (ZF.modelsKP native)
  have name := name_empty_l N (KP.exists_pair (ZF.modelsKP native)) p σ empty
  obtain ⟨u,C,S,L,E,K,ssk⟩ := ssk_exists_l I CM hw c src.1.2.1
  have eq : T = S := Z.1.eq_of_same_members T S (fun x => (fseq x).trans (ssk.params x).symm)
  obtain ⟨K',label,ssk',tL,op⟩ := ssk.reserve_l CM hw src.1 (eq ▸ fn)
  obtain ⟨Wₛ,D₀,J₀,Ys,ds,hs,Fs,As,sh⟩ := ssk'.tree_l Z hw src.1
  obtain ⟨Zg,Yg,dg,hg,lg,rg,Fg,Ag,gn⟩ := gn_tree_exists_l Z hw X P Q
  obtain ⟨B,fb,read⟩ := ZF.exists_constantFunction Z I (source := ω) χx
  obtain ⟨C₀,params,vC,σC,aC,register,Z₀,W,Y₀,b,d,e,h,l,r,F₀,A₀,joint,
    de,df,Zn,Wn,H,an,bn,cn,dn,ln,rn,Y,dx,dh,F,An,link,positive,negative,pos,neg⟩ :=
    qs_context_l Z cr_tree_root_closed_l hw sh gn p.property q.property vX σ.property ax
      (fn0_of_function_l (ZF.modelsKP Z) fb)
  obtain ⟨o,_,ow⟩ := hw.1.1
  have χC := register o χ ((read o χ).mpr ⟨ow,rfl⟩)
  have acc' (y : M.Domain) (hy : M.mem y Vν) : Acc M.mem y :=
    (image_rank_acc_l Z (id : M.Domain → M.Domain)
      (fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨b,h,by₀⟩ => by₀ ▸ h⟩) hν rank).inv hy
  have sound (s : Bool) (U : M.Domain) (tree : Qs_tree_d Z (cr_tree_root_m s) link.tree σ.val a.val U) (x : M.Domain)
      (hx : Tp_projection_d I ω ω Y F U x) :=
    cr_tree_sound_l CM src tr w p q σ a cert hw ba sharp rel pV qV ν Vν ord ων rank acc' O₀ name sh gn
      joint link tree params χC vC σC aC tL op good hx
  have hp := sound true positive pos
  have hn := sound false negative neg
  have disjoint x (hx : Tp_projection_d I ω ω Y F positive x) (hy : Tp_projection_d I ω ω Y F negative x) :=
    (hn x hy) (hp x hx)
  let pair := link.tree.letters.product
  let space := link.tree.sequences
  have hered := ZFC.inaccessible_hereditary_l I CM hw above reg str rV
  let ρ : Env M 62 := ⟨fun i => [ω,c,X,R,χ,V,P,Q,σ.val,α₀,u,C,S,L,E,K',Wₛ,D₀,J₀,Ys,ds,hs,Fs,As,
    Zg,Yg,dg,hg,lg,rg,Fg,Ag,C₀,Z₀,W,Y₀,b,d,e,h,l,r,F₀,A₀,de,df,Zn,Wn,H,an,bn,cn,dn,ln,rn,Y,dx,dh,F,An,
    positive,negative].get i,fun _ => ω⟩
  have empty' (v : M.Domain) (hv : M.mem v σ.val) : False := empty ⟨v,tr σ.val σ.property v hv⟩
    ((image_member_l Subtype.val ni nf).mp hv)
  have data : Formula.satisfies ρ cr_tree_input_m := by
    apply (cr_tree_input_sat_l Z (cr_tree_root_closed_l true) ρ).mpr
    refine ⟨hw,src,tr,cert,wx,ax,empty',σ.property,above,reg,hered,sub,pV,qV,O,valid,sh,gn,joint,link.tree,
      link.projections,params,?_,?_⟩
    · apply (@qs_tree_shape_l M (cr_tree_root_m true) (cr_tree_root_closed_l true) Z _ ρ
      (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9) (.bound 55) (.bound 44) (.bound 45)
      (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54) (.bound 56) (.bound 57) (.bound 58)
      (.bound 59) (.bound 60)).mp
      exact (qs_tree_sat_l Z (cr_tree_root_closed_l true) ρ (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9)
        (.bound 55) (.bound 44) (.bound 45) (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54)
        (.bound 56) (.bound 57) (.bound 58) (.bound 59) (.bound 60) link.tree).mpr pos
    · apply (@qs_tree_shape_l M (cr_tree_root_m false) (cr_tree_root_closed_l false) Z _ ρ
      (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9) (.bound 55) (.bound 44) (.bound 45)
      (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54) (.bound 56) (.bound 57) (.bound 58)
      (.bound 59) (.bound 61)).mp
      exact (qs_tree_sat_l Z (cr_tree_root_closed_l false) ρ (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9)
        (.bound 55) (.bound 44) (.bound 45) (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54)
        (.bound 56) (.bound 57) (.bound 58) (.bound 59) (.bound 61) link.tree).mpr neg
  have outer := v_transitive_l I rθ
  have wθ := outer X xθ ω wx
  have pθ := outer X xθ P p.property
  have prod {A B C : M.Domain} := ZF.v_product_mem_l I Z (A := A) (B := B) (P := C) rθ limθ
  have ysθ := prod xθ wθ sh.letters
  have zgθ := prod pθ wθ gn.inner
  have ygθ := prod xθ zgθ gn.outer
  have zθ := prod ysθ ygθ joint.letters.pair₁
  have w₂θ := prod wθ wθ joint.letters.pair₂
  have jθ := prod zθ w₂θ joint.letters.pair₃
  have znθ := prod jθ wθ link.tree.letters.auxiliary.pair₁
  have wnθ := prod wθ wθ link.tree.letters.auxiliary.pair₂
  have hθ := prod znθ wnθ link.tree.letters.auxiliary.pair₃
  have yθ := prod wθ hθ pair
  have fθ := ZF.v_fseq_mem_l I Z rθ limθ hw wθ yθ space
  have base := (cr_tree_cover_sat_l Z ρ).mp (cr_tree_cover_reflect_l CM ρ data)
  refine ⟨H,Y,F,positive,negative,pair,space,pos.tree,neg.tree,hθ,yθ,fθ,
    v_subset_mem_l I rθ fθ pos.tree.1,v_subset_mem_l I rθ fθ neg.tree.1,
    cr_tree_force_cover_l CM ρ data,hp,hn,?_,?_⟩
  · intro x fx
    rcases base x fx with h | h
    · exact ⟨⟨hp x,fun _ => h⟩,⟨hn x,fun no => (no (hp x h)).elim⟩⟩
    · exact ⟨⟨hp x,fun yes => ((hn x h) yes).elim⟩,⟨hn x,fun _ => h⟩⟩
  intro G gen
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨j,jc,jf,ji⟩ := check_map_l O Z gen hb
  have ground x := (gval_check_map_l O Z gen hb j jc x (j x)).mpr rfl
  let W := extension_l M Z P Q P G
  let ZW := preserves_zf_l O Z gen
  have hw' := image_omega_l (hEN := ZW.1) j ji jf Z (internal_foundation_l O Z gen) hw
    (fun D => KP.difference_exists_d (ZF.modelsKP ZW) D (j ω))
  have cover := cr_signed_extension_cover_l CM src tr w p q σ a hw cert reg above hered sub pV O₀ name sh gn
    joint link params pos neg gen j ground
  have dc := ZFC.dc_l I CM hw
  exact ⟨j,ground,cover,tp_disjoint_image_l Z ZW j ji jf hw hw' dc pair pair space space pos.tree neg.tree disjoint⟩

/-- 指定坍缩的原树、共同地面决定集、好壳俱乐部及下游泛型化所需的秩界。 -/
abbrev Cr_collapse_trees_d {ω : M.Domain} (hw : M.IsOmega ω) (η κ δ ζ m : M.Domain) : Prop :=
    ∃ P Q A α D H Y F positive negative Vδ, V_d I δ Vδ ∧
      Fseq_space_d I ω ζ P ∧
      (∀ p q, Entry_d M p q Q ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p) ∧
      ∃ O : Cond_order_d M P Q P,
      Baire_d I ω A ∧ Cr_sharp_club_d Z ω A α D ∧ Cr_long_d CM ω A (fun r => M.mem r D) ∧
      M.mem κ α ∧ M.mem α m ∧ M.IsRegularCardinal I α ∧
      (∃ B S σ J, Fp_product_d Z ω η B S ∧ Rp_name_d Z ω η B σ ∧
        Cr_task_domain_d I ω A J ∧ Cr_sharp_decision_d ω α B S σ J D ∧
        M.mem A Vδ ∧ M.mem J Vδ ∧ M.mem D Vδ ∧
        ∀ r, M.mem r D ↔ Cr_top_d ω α B S σ r) ∧
      (∃ χ α₀ X T f C, M.mem X Vδ ∧ M.mem T Vδ ∧ M.mem f Vδ ∧ M.mem C Vδ ∧
        Fseq_space_d I ω X T ∧ M.IsSetFunctionFromTo I f T X ∧ Cc_club_d I ω X C ∧
        (∀ Y, Fs_closed_d I ω f Y → ¬ Cr_bad_shell_d I ω χ α₀ X D Y) ∧
        ∀ Y, M.mem Y C → Bh_elem_d I ω X Y ∧ M.mem ω Y ∧ M.mem χ Y ∧ M.mem α₀ Y ∧ Fs_closed_d I ω f Y) ∧
      M.IsCartesianProduct I Y ω H ∧ Fseq_space_d I ω Y F ∧ Tree_d F positive ∧ Tree_d F negative ∧
      M.mem P Vδ ∧ M.mem Q Vδ ∧ M.mem H Vδ ∧ M.mem Y Vδ ∧ M.mem F Vδ ∧ M.mem positive Vδ ∧ M.mem negative Vδ ∧
      Cr_force_cover_d P Q ω Y F positive negative ∧
      (∃ W c R, Cr_rank_cover_d CM κ W c R ω P Q H Y F positive negative ∧
        ∀ {β}, Woodin_d I ζ → M.mem ω β → M.mem β ζ →
          Cr_generic_source_d CM hw c W P Q H Y F positive negative β ζ) ∧
      (∀ x, Fn0_d ω ω x →
        (Tp_projection_d I ω ω Y F positive x ↔ ∃ y, Rc_read_d I ω x y ∧ M.mem y D) ∧
        (Tp_projection_d I ω ω Y F negative x ↔ ¬ ∃ y, Rc_read_d I ω x y ∧ M.mem y D)) ∧
      ∀ {G : M.Domain → Prop} (gen : Generic_d M P Q P G),
        let W := extension_l M Z P Q P G
        let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))
        ∃ j : M.Domain → W.Domain, (∀ a, Gval_d M P Q P G a (j a)) ∧
          (∀ x : W.Domain, Fn0_d (j ω) (j ω) x →
            Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j positive) x ∨
            Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j negative) x) ∧
          (∀ x : W.Domain, Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j positive) x →
            ¬ Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j negative) x)

/-- 指定坍缩的两棵树、用于构造它们的好壳数据都在单塔高度以下，共用同一带全内部长度项秩的地面决定集。
    覆盖断言下传到原序列第一枚 Woodin 的秩模型。若坍缩高度也是 Woodin，
    同一对树的原像及共用的小滤子进入泛型化的固定可数源。 -/
theorem cr_collapse_trees_l {ω η o κ δ ζ m : M.Domain}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η) (empty : ∀ x, ¬ M.mem x o)
    (row : Rd_entry_d o κ η) (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m) (acc : Acc M.mem m)
    (δκ : M.mem δ κ) (wd : Woodin_d I δ) (ζδ : M.mem ζ δ) :
    Cr_collapse_trees_d CM hw η κ δ ζ m := by
  obtain ⟨χ,V,X,c,R,α₀,α,Vδ,A,D,T,f,C,ζχ,χδ,αm,κα,regα,rδ,ωχ,reg,str,rV,sub,vX,rel,xδ,tr,src,cert,wx,χx,ax,
    ba,sharp,long,decision,space,fn,club,tδ,closeδ,cδ,good,points⟩ :=
    cr_good_club_exists_l CM hw seq empty row under meas acc δκ wd ζδ
  obtain ⟨P,ps⟩ := ZF.fseq_space_exists_l I Z hw ζ
  obtain ⟨Q,order,O,relation⟩ := subset_order_l M Z P
  have pV := ZF.v_fseq_mem_l I Z rV reg.isLimitOrdinal hw
    (ZF.v_ordinal_mem_l I Z rV ωχ) (ZF.v_ordinal_mem_l I Z rV ζχ) ps
  have qV := v_relation_mem_l I rV reg.isLimitOrdinal pV (fun t ht => by
    obtain ⟨p,q,pair⟩ := relation t ht
    obtain ⟨hp,hq,_⟩ := (order p q).mp ⟨t,pair,ht⟩
    exact ⟨p,hp,q,hq,pair⟩)
  obtain ⟨e,zero,eω⟩ := hw.1.1
  have ep : M.mem e P := (ps e).mpr ⟨e,eω,(Structure.IsSequenceOfLength.empty I zero).2.1,
    (Structure.IsSequenceOfLength.empty I zero).2.2,fun i hi => (zero i hi).elim⟩
  have valid : ∃ b, M.mem b P ∧ b ≠ P := ⟨e,ep,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ ep)⟩
  have κm := under o κ row
  have χm := meas.1.1.transitive δ (meas.1.1.transitive κ κm δ δκ) χ χδ
  obtain ⟨W,rW⟩ := ZF.v_exists_l I Z meas.1.1
  have limδ : M.IsLimitOrdinal δ := by
    obtain ⟨_,_,_,_,regular,_⟩ := wd
    exact regular.isLimitOrdinal
  have low := ZF.v_mono_l I Z rV rδ (limδ.1.transitive.memberSubset χδ)
  obtain ⟨H,Y,F,U,V',pair,space',tp,tn,hδ,yδ,fδ,uδ,vδ,force,_,_,exactness,coverage⟩ :=
    cr_initial_signed_l CM hw src tr cert wx χx ax ωχ reg str rV sub vX rel limδ rδ xδ
      meas.1 (meas.1.1.transitive χ χm ω ωχ) rW acc space fn ba sharp good pV qV O valid
  obtain ⟨w₀,Wκ,hw₀,wκ,regκ,strκ,rκ,_⟩ := seq.woodin o κ row
  have eq : w₀ = ω := Z.1.eq_of_same_members w₀ ω (fun n => ⟨hw₀.2 ω hw.1 n,hw.2 w₀ hw₀.1 n⟩)
  subst w₀
  obtain ⟨cκ,Rκ,srcκ,certκ⟩ := zc_inaccessible_l CM hw wκ regκ strκ rκ
  have δW := ZF.v_mem_l I Z rδ rκ δκ
  have own := v_transitive_l I rκ Vδ δW
  have aW := image_rank_acc_l Z id (fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩) (acc.inv κm) rκ
  let N := smdl_structure_l I (R := Rκ) srcκ.1.2.1
  let w : N.Domain := ⟨ω,ZF.v_ordinal_mem_l I Z rκ wκ⟩
  let p : N.Domain := ⟨P,own P (low _ pV)⟩
  let q : N.Domain := ⟨Q,own Q (low _ qV)⟩
  let h : N.Domain := ⟨H,own H hδ⟩
  let y : N.Domain := ⟨Y,own Y yδ⟩
  let f₀ : N.Domain := ⟨F,own F fδ⟩
  let t : N.Domain := ⟨U,own U uδ⟩
  let s : N.Domain := ⟨V',own V' vδ⟩
  have localCover := Cr_force_cover_d.pull_l CM srcκ (v_transitive_l I rκ) aW
    w p q h y f₀ t s hw certκ pair space' tp tn O force
  have ranked : Cr_rank_cover_d CM κ Wκ cκ Rκ ω P Q H Y F U V' :=
    ⟨rκ,srcκ,certκ,w.property,p.property,q.property,h.property,y.property,f₀.property,t.property,s.property,localCover⟩
  have disj x (hp : Tp_projection_d I ω ω Y F U x) (hn : Tp_projection_d I ω ω Y F V' x) : False := by
    have real : Fn0_d ω ω x := by
      obtain ⟨_,_,_,fx⟩ := hp
      exact fn0_of_function_l (ZF.modelsKP Z) fx.1
    exact ((exactness x real).2.mp hn) ((exactness x real).1.mp hp)
  have source {β} (wdζ : Woodin_d I ζ) (wβ : M.mem ω β) (βζ : M.mem β ζ) :=
    Cr_rank_cover_d.hull_l CM ranked hw regκ.isLimitOrdinal
      (ZF.v_ordinal_mem_l I Z rκ (regκ.isCardinal.1.transitive δ δκ ζ ζδ))
      wdζ wβ βζ ps order pair space' tp tn disj
  exact ⟨P,Q,A,α,D,H,Y,F,U,V',Vδ,rδ,ps,order,O,ba,sharp,long,κα,αm,regα,decision,
    ⟨χ,α₀,X,T,f,C,xδ,tδ,closeδ,cδ,space,fn,club,good,fun Y h => by
      obtain ⟨elem,ωY,χY,aY,closed,_⟩ := points Y h
      exact ⟨elem,ωY,χY,aY,closed⟩⟩,
    pair,space',tp,tn,low _ pV,low _ qV,hδ,yδ,fδ,uδ,vδ,force,⟨Wκ,cκ,Rκ,ranked,source⟩,exactness,coverage⟩

/-- 从指定坍缩高度上方的同一个 Woodin 极限选择塔高和原序列。
    全部序列坐标的上界和首项的实际图条目随两棵原树一起交付。 -/
theorem cr_collapse_trees_limit_l {ω Λ ζ m : M.Domain}
    (hw : M.IsOmega ω) (hΛ : M.IsOrdinal Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (ζΛ : M.mem ζ Λ) (Λm : M.mem Λ m) (meas : Measurable_d I m) (acc : Acc M.mem m) :
    ∃ δ η o κ, Woodin_d I δ ∧ M.mem ζ δ ∧ M.mem δ Λ ∧
      Wd_sequence_d I ω η ∧ (∀ x, ¬ M.mem x o) ∧ Rd_entry_d o κ η ∧
      M.mem δ κ ∧ (∀ i a, Rd_entry_d i a η → M.mem a Λ) ∧
      Cr_collapse_trees_d CM hw η κ δ ζ m := by
  obtain ⟨δ,δΛ,ζδ,wd⟩ := cof ζ ζΛ
  obtain ⟨η,o,κ,seq,empty,row,δκ,upper⟩ := wd_bounded_sequence_l I Z hw hΛ δΛ cof
  have under i a (h : Rd_entry_d i a η) := meas.1.1.transitive Λ Λm a (upper i a h)
  exact ⟨δ,η,o,κ,wd,ζδ,δΛ,seq,empty,row,δκ,upper,cr_collapse_trees_l CM hw seq empty row under meas acc δκ wd ζδ⟩

end YesMetaZFC.SetTheory.Stationary
