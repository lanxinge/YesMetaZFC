import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeDisjoint
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection

/-! # 两个投影的同长交树及其字面像 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate Tp_fork_d / tp_fork_m (C w p) in M :=
  ⟪∃ a b s r, kpair0_sat_l(w,a,s) ∧ kpair0_sat_l(s,b,r) ∧ kpair0_sat_l(p,a,b) ∧ p ∈ C⟫

private theorem tp_fork_map_l {A Γ Λ D B C : M.Domain}
    (supports : M.IsCartesianProduct I D Γ Λ)
    (prod : M.IsCartesianProduct I B A D) (target : M.IsCartesianProduct I C A Γ) :
    ∃ g, M.IsSetFunctionFromTo I g B C ∧ ∀ w p, Rd_entry_d w p g ↔ M.mem w B ∧ Tp_fork_d C w p := by
  let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  let φ : BinarySchema 1 := {code := closedₛ tp_fork_m (.bound 2) (.bound 1) .newest}
  have at₀ w p : φ.denote ρ w p ↔ Tp_fork_d C w p := readₛ tp_fork_sat_l Z.1 ..
  obtain_dep ⟨g,fg,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := B) (target := C)
    (fun w wB => by
      obtain_dep ⟨a,aA,s,sD,ws⟩ := (prod w).mp wB
      obtain_dep ⟨b,bΓ,r,_,sr⟩ := (supports s).mp sD
      obtain_dep ⟨p,ap⟩ := (I).total a b
      exact ⟨p,(at₀ w p).mpr ⟨a,b,s,r,ws,sr,ap,(target p).mpr ⟨a,aA,b,bΓ,ap⟩⟩⟩)
    (fun w _ p p' h h' => by
      obtain_dep ⟨a,b,s,r,ws,sr,pab,_⟩ := (at₀ w p).mp h
      obtain_dep ⟨a',b',s',r',ws',sr',pab',_⟩ := (at₀ w p').mp h'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ws ws'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M sr sr'
      exact kpair_unique_l M Z.1 pab pab')
    (fun w p _ h => by
      obtain_dep ⟨_,_,_,_,_,_,_,hp⟩ := (at₀ w p).mp h
      exact hp)
  exact ⟨g,fg,fun w p => (read w p).trans (and_congr_right fun _ => at₀ w p)⟩

private set_predicate Tp_fork_right_d / tp_fork_right_m (C w p) in M :=
  ⟪∃ a b s r, kpair0_sat_l(w,a,s) ∧ kpair0_sat_l(s,b,r) ∧ kpair0_sat_l(p,a,r) ∧ p ∈ C⟫

private theorem tp_fork_right_map_l {A Γ Λ D B C : M.Domain}
    (supports : M.IsCartesianProduct I D Γ Λ)
    (prod : M.IsCartesianProduct I B A D) (target : M.IsCartesianProduct I C A Λ) :
    ∃ g, M.IsSetFunctionFromTo I g B C ∧ ∀ w p, Rd_entry_d w p g ↔ M.mem w B ∧ Tp_fork_right_d C w p := by
  let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  let φ : BinarySchema 1 := {code := closedₛ tp_fork_right_m (.bound 2) (.bound 1) .newest}
  have at₀ w p : φ.denote ρ w p ↔ Tp_fork_right_d C w p := readₛ tp_fork_right_sat_l Z.1 ..
  obtain_dep ⟨g,fg,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := B) (target := C)
    (fun w wB => by
      obtain_dep ⟨a,aA,s,sD,ws⟩ := (prod w).mp wB
      obtain_dep ⟨b,_,r,rΛ,sr⟩ := (supports s).mp sD
      obtain_dep ⟨p,ap⟩ := (I).total a r
      exact ⟨p,(at₀ w p).mpr ⟨a,b,s,r,ws,sr,ap,(target p).mpr ⟨a,aA,r,rΛ,ap⟩⟩⟩)
    (fun w _ p p' h h' => by
      obtain_dep ⟨a,b,s,r,ws,sr,pab,_⟩ := (at₀ w p).mp h
      obtain_dep ⟨a',b',s',r',ws',sr',pab',_⟩ := (at₀ w p').mp h'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ws ws'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M sr sr'
      exact kpair_unique_l M Z.1 pab pab')
    (fun w p _ h => by
      obtain_dep ⟨_,_,_,_,_,_,_,hp⟩ := (at₀ w p).mp h
      exact hp)
  exact ⟨g,fg,fun w p => (read w p).trans (and_congr_right fun _ => at₀ w p)⟩

private theorem tp_zip_decode_l {ω Γ Λ D w : M.Domain} (prod : M.IsCartesianProduct I D Γ Λ)
    (fw : Fn0_d ω D w) :
    ∃ u v, Fn0_d ω Γ u ∧ Fn0_d ω Λ v ∧ Td_zip_d u v w := by
  obtain_dep ⟨f,g,ff,fg,read⟩ := cl_pair_maps_l Z prod
  obtain_dep ⟨u,fu,wu⟩ := ZF.fseq_compose_l I Z ff (fn0_function_l K fw)
  obtain_dep ⟨v,fv,wv⟩ := ZF.fseq_compose_l I Z fg (fn0_function_l K fw)
  exact ⟨u,v,fn0_of_function_l K fu,fn0_of_function_l K fv,
    td_zip_of_recode_l Z prod ff fg read (fn0_function_l K fw) wu wv⟩

private theorem tp_fork_recode_l {ω Γ Λ D Y C f g x u v s w p q : M.Domain}
    (ff : M.IsSetFunctionFromTo I f Y C) (fg : M.IsSetFunctionFromTo I g Y D)
    (read : ∀ w a s b c p q, M.mem w Y → KPair_d M w a s → KPair_d M s b c →
      KPair_d M p a b → KPair_d M q a c → Rd_entry_d w p f ∧ Rd_entry_d w q g)
    (fw : Fn0_d ω Y w) (fu : Fn0_d ω Γ u) (fv : Fn0_d ω Λ v)
    (fp : M.IsSetRelation I p) (fq : M.IsSetRelation I q)
    (xsw : Td_zip_d x s w) (uvs : Td_zip_d u v s) (xup : Td_zip_d x u p) (xvq : Td_zip_d x v q) :
    Fseq_recode_d I f w p ∧ Fseq_recode_d I g w q := by
  refine ⟨⟨fp,fun i p' => ⟨?_,?_⟩⟩,⟨fq,fun i q' => ⟨?_,?_⟩⟩⟩
  · intro ip
    obtain_dep ⟨a,b,ia,ib,ab⟩ := (xup i p').mp ip
    obtain_dep ⟨c,_,ic⟩ := fv.2.1 i (fu.bound_l ib).1
    obtain_dep ⟨s',sb⟩ := (I).total b c
    obtain_dep ⟨w',wa⟩ := (I).total a s'
    obtain_dep ⟨q',ac⟩ := (I).total a c
    have iw := (xsw i w').mpr ⟨a,s',ia,(uvs i s').mpr ⟨b,c,ib,ic,sb⟩,wa⟩
    exact ⟨w',iw,(read w' a s' b c p' q' (fw.bound_l iw).2 wa sb ab ac).1⟩
  · rintro ⟨w',iw,wp⟩
    obtain_dep ⟨a,s',ia,is,wa⟩ := (xsw i w').mp iw
    obtain_dep ⟨b,c,ib,ic,sb⟩ := (uvs i s').mp is
    obtain ⟨p₀,ab⟩ := (I).total a b
    obtain ⟨q₀,ac⟩ := (I).total a c
    have eq := ff.1.2 w' p₀ p' (read w' a s' b c p₀ q₀ (fw.bound_l iw).2 wa sb ab ac).1 wp
    exact eq ▸ (xup i p₀).mpr ⟨a,b,ia,ib,ab⟩
  · intro iq
    obtain_dep ⟨a,c,ia,ic,ac⟩ := (xvq i q').mp iq
    obtain_dep ⟨b,_,ib⟩ := fu.2.1 i (fv.bound_l ic).1
    obtain_dep ⟨s',sb⟩ := (I).total b c
    obtain_dep ⟨w',wa⟩ := (I).total a s'
    obtain_dep ⟨p',ab⟩ := (I).total a b
    have iw := (xsw i w').mpr ⟨a,s',ia,(uvs i s').mpr ⟨b,c,ib,ic,sb⟩,wa⟩
    exact ⟨w',iw,(read w' a s' b c p' q' (fw.bound_l iw).2 wa sb ab ac).2⟩
  · rintro ⟨w',iw,wq⟩
    obtain_dep ⟨a,s',ia,is,wa⟩ := (xsw i w').mp iw
    obtain_dep ⟨b,c,ib,ic,sb⟩ := (uvs i s').mp is
    obtain ⟨p₀,ab⟩ := (I).total a b
    obtain ⟨q₀,ac⟩ := (I).total a c
    have eq := fg.1.2 w' q₀ q' (read w' a s' b c p₀ q₀ (fw.bound_l iw).2 wa sb ab ac).2 wq
    exact eq ▸ (xvq i q₀).mpr ⟨a,c,ia,ic,ac⟩

private theorem tp_inter_read_l {ω A Γ Λ D Y C L H F G T S f g U V W x : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Y A Γ) (pair' : M.IsCartesianProduct I C A Λ)
    (supports : M.IsCartesianProduct I D Γ Λ) (prod : M.IsCartesianProduct I L A D)
    (space : Fseq_space_d I ω L H) (ws : Fseq_space_d I ω Y F) (ws' : Fseq_space_d I ω C G)
    (ff : M.IsSetFunctionFromTo I f L Y) (fg : M.IsSetFunctionFromTo I g L C)
    (read : ∀ w a s b c p q, M.mem w L → KPair_d M w a s → KPair_d M s b c →
      KPair_d M p a b → KPair_d M q a c → Rd_entry_d w p f ∧ Rd_entry_d w q g)
    (pu : Tr_pull_d I f H T U) (pv : Tr_pull_d I g H S V)
    (iv : ∀ w, M.mem w W ↔ M.mem w U ∧ M.mem w V) :
    Tp_projection_d I ω A L H W x ↔
      Tp_projection_d I ω A Y F T x ∧ Tp_projection_d I ω A C G S x := by
  have reflect {s w u v p q : M.Domain}
      (fw : Fn0_d ω L w) (fu : Fn0_d ω Γ u) (fv : Fn0_d ω Λ v)
      (fp : Fn0_d ω Y p) (fq : Fn0_d ω C q)
      (xsw : Td_zip_d x s w) (uvs : Td_zip_d u v s) (xup : Td_zip_d x u p) (xvq : Td_zip_d x v q) :
      Branch_d H W w ↔ Branch_d F T p ∧ Branch_d G S q := by
    obtain_dep ⟨wp,wq⟩ := tp_fork_recode_l Z ff fg read fw fu fv (fn0_function_l K fp).1.1 (fn0_function_l K fq).1.1
      xsw uvs xup xvq
    exact (tree_inter_branch_l iv).trans (and_congr
      (pu.branch_l I Z hw ff space ws (fn0_function_l K fw) wp)
      (pv.branch_l I Z hw fg space ws' (fn0_function_l K fw) wq))
  constructor
  · intro h
    have fx := fn0_of_function_l K (h.elim fun _ h => h.2.2.1)
    obtain_dep ⟨s,w,fs,fw,xsw,bw⟩ := (tp_zip_branch_l Z prod fx).mp h
    obtain_dep ⟨u,v,fu,fv,uvs⟩ := tp_zip_decode_l Z supports fs
    obtain_dep ⟨p,fp,xup⟩ := td_zip_exists_l Z pair fx fu
    obtain_dep ⟨q,fq,xvq⟩ := td_zip_exists_l Z pair' fx fv
    obtain_dep ⟨bp,bq⟩ := (reflect fw fu fv fp fq xsw uvs xup xvq).mp bw
    exact ⟨(tp_zip_branch_l Z pair fx).mpr ⟨u,p,fu,fp,xup,bp⟩,
      (tp_zip_branch_l Z pair' fx).mpr ⟨v,q,fv,fq,xvq,bq⟩⟩
  · rintro ⟨hp,hq⟩
    have fx := fn0_of_function_l K (hp.elim fun _ h => h.2.2.1)
    obtain_dep ⟨u,p,fu,fp,xup,bp⟩ := (tp_zip_branch_l Z pair fx).mp hp
    obtain_dep ⟨v,q,fv,fq,xvq,bq⟩ := (tp_zip_branch_l Z pair' fx).mp hq
    obtain_dep ⟨s,fs,uvs⟩ := td_zip_exists_l Z supports fu fv
    obtain_dep ⟨w,fw,xsw⟩ := td_zip_exists_l Z prod fx fs
    exact (tp_zip_branch_l Z prod fx).mpr ⟨s,w,fs,fw,xsw,(reflect fw fu fv fp fq xsw uvs xup xvq).mpr ⟨bp,bq⟩⟩

/-- 同步交树使用原两个支撑的实际乘积。沿满成员嵌入仍逐枝计算交集。 -/
theorem tp_projection_inter_l {ω A Γ Λ Y C F G T S : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Y A Γ) (pair' : M.IsCartesianProduct I C A Λ)
    (ws : Fseq_space_d I ω Y F) (ws' : Fseq_space_d I ω C G) (ht : Tree_d F T) (hs : Tree_d G S) :
    ∃ D L H W, M.IsCartesianProduct I L A D ∧ Fseq_space_d I ω L H ∧ Tree_d H W ∧
      (∀ x, Tp_projection_d I ω A L H W x ↔
        Tp_projection_d I ω A Y F T x ∧ Tp_projection_d I ω A C G S x) ∧
      ∀ (N : Structure.{v}) (ZN : N.Models ZF) (e : M.Domain → N.Domain), Function.Injective e →
        (∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) →
        N.IsOmega (e ω) → ∀ x,
          (Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e A) (e L) (e H) (e W) x ↔
            Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e A) (e Y) (e F) (e T) x ∧
            Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e A) (e C) (e G) (e S) x) := by
  obtain_dep ⟨D,supports⟩ := ZF.exists_cartesianProduct Z I Γ Λ
  obtain_dep ⟨L,prod⟩ := ZF.exists_cartesianProduct Z I A D
  obtain_dep ⟨H,space⟩ := ZF.fseq_space_exists_l I Z hw L
  obtain_dep ⟨f,ff,readf⟩ := tp_fork_map_l Z supports prod pair
  obtain_dep ⟨g,fg,readg⟩ := tp_fork_right_map_l Z supports prod pair'
  obtain_dep ⟨U,pu⟩ := tr_pull_exists_l I Z f H T
  obtain_dep ⟨V,pv⟩ := tr_pull_exists_l I Z g H S
  obtain_dep ⟨W,iv⟩ := tree_inter_exists_l Z U V
  have read w a s b c p q (wL : M.mem w L) (wa : KPair_d M w a s) (sb : KPair_d M s b c)
      (pa : KPair_d M p a b) (qa : KPair_d M q a c) :
      Rd_entry_d w p f ∧ Rd_entry_d w q g := by
    obtain_dep ⟨a',aA,s',sD,ws⟩ := (prod w).mp wL
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M wa ws
    obtain_dep ⟨b',bΓ,c',cΛ,sb'⟩ := (supports s).mp sD
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sb sb'
    exact ⟨(readf w p).mpr ⟨wL,a,b,s,c,wa,sb,pa,(pair p).mpr ⟨a,aA,b,bΓ,pa⟩⟩,
      (readg w q).mpr ⟨wL,a,b,s,c,wa,sb,qa,(pair' q).mpr ⟨a,aA,c,cΛ,qa⟩⟩⟩
  refine_pack ⟨D,L,H,W,prod,space,tree_inter_l (pu.tree_l I Z ff space ws ht) (pv.tree_l I Z fg space ws' hs) iv,
    fun x => tp_inter_read_l Z hw pair pair' supports prod space ws ws' ff fg read pu pv iv,?_⟩
  intro N ZN e ei ef hw'
  let KN := ZF.modelsKP ZN
  let J := kp_pair_l KN
  have pr {P Q R : M.Domain} (h : M.IsCartesianProduct I P Q R) : N.IsCartesianProduct J (e P) (e Q) (e R) :=
    image_product_l (hEN := ZN.1) (hPN := KP.exists_pair KN) e ei ef h
  have fn {h P Q : M.Domain} (f : M.IsSetFunctionFromTo I h P Q) : N.IsSetFunctionFromTo J (e h) (e P) (e Q) :=
    image_function_l (hEN := ZN.1) (hPN := KP.exists_pair KN) e ei ef f
  have words {P F : M.Domain} (h : Fseq_space_d I ω P F) := image_fseq_l Z ZN e ei ef hw hw' h
  have read' w a s b c p q (wL : N.mem w (e L)) (wa : KPair_d N w a s) (sb : KPair_d N s b c)
      (pa : KPair_d N p a b) (qa : KPair_d N q a c) :
      Rd_entry_d w p (e f) ∧ Rd_entry_d w q (e g) := by
    obtain ⟨w₀,hw₀,rfl⟩ := (ef L w).mp wL
    obtain_dep ⟨a₀,_,s₀,sD,as₀⟩ := (prod w₀).mp hw₀
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N wa (image_kpair_l e ef as₀)
    obtain_dep ⟨b₀,_,c₀,_,bc₀⟩ := (supports s₀).mp sD
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N sb (image_kpair_l e ef bc₀)
    obtain ⟨p₀,ap₀⟩ := (I).total a₀ b₀
    obtain ⟨q₀,aq₀⟩ := (I).total a₀ c₀
    have pe := kpair_unique_l N ZN.1 pa (image_kpair_l e ef ap₀)
    have qe := kpair_unique_l N ZN.1 qa (image_kpair_l e ef aq₀)
    obtain_dep ⟨fp,gq⟩ := read w₀ a₀ s₀ b₀ c₀ p₀ q₀ hw₀ as₀ bc₀ ap₀ aq₀
    exact ⟨pe.symm ▸ (image_entry_iff_l e ei ef (KP.exists_pair K) ZN.1 w₀ p₀ f).mp fp,
      qe.symm ▸ (image_entry_iff_l e ei ef (KP.exists_pair K) ZN.1 w₀ q₀ g).mp gq⟩
  have iv' w : N.mem w (e W) ↔ N.mem w (e U) ∧ N.mem w (e V) := by
    constructor
    · intro h
      obtain ⟨w₀,ww,rfl⟩ := (ef W w).mp h
      exact ⟨(image_member_l e ei ef).mpr ((iv w₀).mp ww).1,(image_member_l e ei ef).mpr ((iv w₀).mp ww).2⟩
    · rintro ⟨wu,wv⟩
      obtain ⟨w₀,wu₀,rfl⟩ := (ef U w).mp wu
      exact (image_member_l e ei ef).mpr ((iv w₀).mpr ⟨wu₀,(image_member_l e ei ef).mp wv⟩)
  exact fun x => tp_inter_read_l ZN hw' (pr pair) (pr pair') (pr supports) (pr prod)
    (words space) (words ws) (words ws') (fn ff) (fn fg) read'
    (image_tree_pullback_l Z ZN e ei ef ff space pu) (image_tree_pullback_l Z ZN e ei ef fg space pv) iv'

end YesMetaZFC.SetTheory.LargeCardinal
