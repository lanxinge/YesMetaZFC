import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredLimit
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportFirst
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailCopy

/-! # 原吸收首步与同一序数图的下一条正规边 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原上层目标到末模型的实际常值图及全部序数节点共用同一末商。 -/
structure Nm_tail_frame_d (ω κ ℓ U c Y L B p F V g W R A d J : M.Domain) : Prop where
  frame : Nm_limit_frame_d Z ω κ ℓ U Y L B p F V g W R
  terminal : Smem_d I d W R
  elementary : Di_elementary_d I ω L B p F V
  seeds : M.IsSetFunctionFromTo I A ℓ W
  iteration : Nm_ord_iter_d Z ω κ U Y c ℓ B p F V g A
  increasing : ∀ i j x y, M.mem i j → Rd_entry_d i x A → Rd_entry_d j y A → M.mem x y
  origin : Smap_d I ω c d Y W J
  zero : ∃ o, (∀ x, ¬ M.mem x o) ∧ M.mem o ℓ ∧
    ∀ z, (∃ x, Rd_entry_d x z J) ↔ ∃ a, Rd_entry_d a o p ∧ Rd_entry_d a z g

/-- 一号节点的规范传递模型和原吸收首步的实际目标相同。
用零号节点的像识别同一首步函数，再读取二号节点的正规超幂。 -/
theorem nm_first_next_l {ω κ ℓ U c X Rₓ d Y S i : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ℓ) (xκ : M.mem κ X)
    (src : Smem_d I c X Rₓ) (tx : M.TransitiveSet X)
    (mx : Smem_d I d Y S) (ty : M.TransitiveSet Y) (first : Smap_d I ω c d X Y i)
    (chart : Nm_tail_chart_d Z ω κ ℓ U c X Y i) :
    ∃ L B p F V g W R Q dW J n m d₀ A R₀ d₁ A' R₁ h h' e Y' S' k D u a,
      Nm_tail_frame_d Z ω κ ℓ U c X L B p F V g W R Q dW J ∧ M.SuccessorOf m n ∧ M.mem m ℓ ∧
      Di_stage_d I B p V n d₀ A R₀ ∧ Di_stage_d I B p V m d₁ A' R₁ ∧
      M.IsSetBijectionFromTo I h Y A ∧ M.IsSetBijectionFromTo I h' Y' A' ∧
      Smem_d I e Y' S' ∧ M.TransitiveSet Y' ∧ Smap_d I ω d e Y Y' k ∧
      Rd_entry_d κ D i ∧ Rd_entry_d U u i ∧ Nm_normal_step_d Z ω Y S Y' e k D u a ∧
      ∀ x y b b', Rd_entry_d x b h → Rd_entry_d y b' h' → (Rd_entry_d x y k ↔ Rd_entry_d b b' F) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨L,B,p,F,V,g,W,R,o,n,j,Aₛ,frame,elem,fa,iter,inc,_,empty,_,ho,hn,ij,atom,range,zero⟩ := chart
  have ⟨S₀,G,A₀,Q,E₀,E,q,C,T,f,g₀,space,funs,terms,edge,diag,eqv,quot,tw,bf,_,_,sys,_,limit,mem,order,row,move,cone,_⟩ := frame
  obtain_dep ⟨m,ms⟩ := KP.exists_successor kp n
  obtain_dep ⟨v,hv,nv⟩ := lim.2.2 n hn
  have hm : M.mem m ℓ := ordinal_down_l kp (KP.successor_isOrdinal kp (lim.1.mem hn) ms) lim.1
    (fun x hx => ((ms x).mp hx).elim (fun h => (lim.1.mem hv).transitive n nv x h)
      (fun e => (Z.1.eq_of_same_members x n e).symm ▸ nv)) hv
  have tags a (ha : M.mem a ℓ) : ∃ d A R, Di_stage_d I B p V a d A R := by
    obtain_dep ⟨t,ht,_⟩ := nm_ground_term_l Z (ℓ := a) hw funs xκ
    obtain_dep ⟨x,_,tx⟩ := quot.projection.function.2.1 t ((terms t).mpr (nm_term_mono_l Z ht (lim.1.transitive a ha)))
    obtain_dep ⟨b,ba,_⟩ := (row a x).mpr ⟨ha,t,ht,tx⟩
    exact di_stage_exists_l Z sys ba
  obtain_dep ⟨d₀,A,R₀,s₀⟩ := tags n hn
  obtain_dep ⟨d₁,A',R₁,s₁⟩ := tags m hm
  obtain_dep ⟨d',Y₀,S',e,Y',T',h,h',k,J,a,m₀,D,u,ej,kD,uU,native,m',t₀,t',bh,bh',eh,eh',ek,normal,arr,coord,root⟩ :=
    iter n m d₀ A R₀ d₁ A' R₁ ms s₀ s₁
  have tailIn : ∃ x, M.mem x W := by
    obtain_dep ⟨x,hx⟩ := s₀.1.2.1
    exact (limit.projection.2.1 x ((s₀.2.1 x).mp hx).1).imp fun _ h => h.1
  obtain_dep ⟨dW,cW⟩ := (I).total W R
  have mW : Smem_d I dW W R := ⟨⟨cW,tailIn,limit.graph,limit.bounded⟩,mem⟩
  obtain_dep ⟨l,el,ls⟩ := di_elementary_limit_l Z hw sys limit elem s₀ mW.1
  obtain_dep ⟨b,bb,eb,comm⟩ := nm_stage_iso_l Z hw sys limit s₀ mx.1 ij
    (fun x y v w xv yw => ((mx.2 x y).trans
      ((and_iff_right (ij.1.input_mem_of_pairMember xv)).trans
        (and_iff_right (ij.1.input_mem_of_pairMember yw)))).trans
      ((atom x y v w xv yw).trans ((mem v w).trans
        ((and_iff_right (ij.1.output_mem_of_pairMember xv)).trans
          (and_iff_right (ij.1.output_mem_of_pairMember yw)))).symm)) range
  obtain_dep ⟨b₂,eb₂,bs⟩ := smap_comp_l I Z eb el
  have eq₀ : b₂ = j := (fn0_of_function_l kp eb₂.1.1).ext_l Z.1 (fn0_of_function_l kp ij.1)
    (fun x hx => by
      obtain_dep ⟨v,_,xv⟩ := eb₂.1.1.2.2 x hx
      obtain_dep ⟨_,z,xz,zv⟩ := (bs x v).mp xv
      exact ⟨v,xv,comm x z v xz ((ls z v).mp zv).2⟩)
  subst b₂
  obtain_dep ⟨h₂,eh₂,hs⟩ := smap_comp_l I Z eh el
  have hRange v : (∃ x, Rd_entry_d x v h₂) ↔ ∃ z, Rd_entry_d z n p ∧ Rd_entry_d z v g := by
    constructor
    · rintro ⟨x,xv⟩
      obtain_dep ⟨_,b,xb,bv⟩ := (hs x v).mp xv
      exact ⟨b,((s₀.2.1 b).mp (eh.1.1.output_mem_of_pairMember xb)).2,((ls b v).mp bv).2⟩
    · rintro ⟨b,bn,bv⟩
      have bA := (s₀.2.1 b).mpr ⟨(sys.index.bound_l bn).1,bn⟩
      obtain_dep ⟨x,hx,xb⟩ := bh.2 b bA
      exact ⟨x,(hs x v).mpr ⟨hx,b,xb,(ls b v).mpr ⟨bA,bv⟩⟩⟩
  obtain_dep ⟨H,rr⟩ := ZF.exists_range_of_setFunction Z I ij.1.1 ij.1.2.1
  have ⟨eY,ehj⟩ := nm_range_return_unique_l Z hw mx m₀ mW ty t₀ eb₂ eh₂ rr
    (fun x => (rr x).trans ((range x).trans (hRange x).symm))
  subst Y₀ h₂
  obtain_dep ⟨ec,es⟩ := smem_unique_l I Z.1 m₀ mx
  subst d' S'
  obtain_dep ⟨P,ep,ps⟩ := smap_comp_l I Z first eb₂
  obtain_dep ⟨P',ep',ps'⟩ := smap_comp_l I Z ej eb₂
  have same v : (∃ x, Rd_entry_d x v P) ↔ ∃ x, Rd_entry_d x v P' := by
    have p₀ : (∃ x, Rd_entry_d x v P) ↔ ∃ x y, Rd_entry_d x y i ∧ Rd_entry_d y v j :=
      exists_congr fun x => (ps x v).trans ⟨And.right,fun h => ⟨first.1.1.input_mem_of_pairMember h.choose_spec.1,h⟩⟩
    have p₁ : (∃ x, Rd_entry_d x v P') ↔ ∃ x y b, Rd_entry_d x y J ∧ Rd_entry_d y b h ∧ Rd_entry_d b v g := by
      constructor
      · rintro ⟨x,xv⟩
        obtain_dep ⟨_,y,xy,yv⟩ := (ps' x v).mp xv
        obtain_dep ⟨_,b,yb,bv⟩ := (hs y v).mp yv
        exact_pack ⟨x,y,b,xy,yb,((ls b v).mp bv).2⟩
      · rintro ⟨x,y,b,xy,yb,bv⟩
        have bA := eh.1.1.output_mem_of_pairMember yb
        exact ⟨x,(ps' x v).mpr ⟨ej.1.1.input_mem_of_pairMember xy,y,xy,
          (hs y v).mpr ⟨eh.1.1.input_mem_of_pairMember yb,b,yb,(ls b v).mpr ⟨bA,bv⟩⟩⟩⟩
    exact p₀.trans ((zero v).trans ((root o v ho empty).symm.trans p₁.symm))
  obtain_dep ⟨Q,qr⟩ := ZF.exists_range_of_setFunction Z I ep.1.1.1 ep.1.1.2.1
  have eP := (nm_range_return_unique_l Z hw src src mW tx tx ep ep' qr
    (fun x => (qr x).trans (same x))).2
  have eJ : J = i := (fn0_of_function_l kp ej.1.1).ext_l Z.1 (fn0_of_function_l kp first.1.1)
    (fun x hx => by
      obtain_dep ⟨y,hy,xy⟩ := ej.1.1.2.2 x hx
      obtain_dep ⟨z,_,yz⟩ := ij.1.2.2 y hy
      have px := (ps' x z).mpr ⟨hx,y,xy,yz⟩
      obtain_dep ⟨_,w,xw,wz⟩ := (ps x z).mp (eP.symm ▸ px)
      exact ⟨y,xy,ij.2 y w z yz wz ▸ xw⟩)
  subst J
  have rootRow z : (∃ x, Rd_entry_d x z P) ↔ ∃ a, Rd_entry_d a o p ∧ Rd_entry_d a z g :=
    (exists_congr fun x => (ps x z).trans ⟨And.right,fun h =>
      ⟨first.1.1.input_mem_of_pairMember h.choose_spec.1,h⟩⟩).trans (zero z)
  exact_pack ⟨L,B,p,F,V,g,W,R,Aₛ,dW,P,n,m,d₀,A,R₀,d₁,A',R₁,h,h',e,Y',T',k,D.val,u.val,a,
    ⟨frame,mW,elem,fa,iter,inc,ep,o,empty,ho,rootRow⟩,ms,hm,s₀,s₁,bh,bh',m',t',ek,kD,uU,normal,arr⟩

/-- 原首步之后，下一张复制方块及其源侧良基正规超幂。 -/
noncomputable def Nm_tail_next_d (ω κ ℓ U d₀ Y c X R d Y₁ π k μ : M.Domain) : Prop :=
  ∃ L B p F V g W S Aₛ dW J n m c₀ A R₀ c₁ A' R₁ h h' e Y₂ T j a X₂ R₂ i π₂ G b q C Q s,
    Nm_tail_frame_d Z ω κ ℓ U d₀ Y L B p F V g W S Aₛ dW J ∧ M.SuccessorOf m n ∧ M.mem m ℓ ∧
    Di_stage_d I B p V n c₀ A R₀ ∧ Di_stage_d I B p V m c₁ A' R₁ ∧
    M.IsSetBijectionFromTo I h Y₁ A ∧ M.IsSetBijectionFromTo I h' Y₂ A' ∧
    (∀ x y b b', Rd_entry_d x b h → Rd_entry_d y b' h' → (Rd_entry_d x y j ↔ Rd_entry_d b b' F)) ∧
    Smem_d I e Y₂ T ∧ M.TransitiveSet Y₂ ∧ Smap_d I ω d e Y₁ Y₂ j ∧
    Smem_d I a X₂ R₂ ∧ M.TransitiveSet X₂ ∧ Smap_d I ω c a X X₂ i ∧ Smap_d I ω a e X₂ Y₂ π₂ ∧
    (∀ x y x' y', Rd_entry_d x y π → Rd_entry_d x x' i → Rd_entry_d y y' j → Rd_entry_d x' y' π₂) ∧
    (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d k X f) ∧ Rp_model_d I k X μ R b G q C Q ∧
    Wf_rel_d C Q ∧ Wc_graph_d C Q s ∧ M.IsSetBijectionFromTo I s C X₂ ∧
    ∀ x y, Rd_entry_d x y i ↔ M.mem x X ∧ ∃ f D, M.mem f G ∧ Rs_const_d k x f ∧ Rd_entry_d f D q ∧ Rd_entry_d D y s

/-- 对已经完成的原吸收首步，沿其真正的返回腿复制同一序数图的第二步。 -/
theorem nm_tail_next_l {ω κ ℓ U Y d₀ R₀ c X R d Y₁ S π j k μ k₁ μ₁ : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ℓ) (oκ : M.IsOrdinal κ) (xκ : M.mem κ Y)
    (src₀ : Smem_d I d₀ Y R₀) (t₀ : M.TransitiveSet Y)
    (src : Smem_d I c X R) (tx : M.TransitiveSet X) (dst : Smem_d I d Y₁ S) (ty : M.TransitiveSet Y₁)
    (first : Smap_d I ω d₀ d Y Y₁ j) (ret : Smap_d I ω c d X Y₁ π)
    (kk : Rd_entry_d k k₁ π) (uu : Rd_entry_d μ μ₁ π)
    (κk : Rd_entry_d κ k₁ j) (Uu : Rd_entry_d U μ₁ j)
    (th : Sc_theory_d I ω X R) (cl : Sc_collection_d I ω X R)
    (chart : Nm_tail_chart_d Z ω κ ℓ U d₀ Y Y₁ j) :
    Nm_tail_next_d Z ω κ ℓ U d₀ Y c X R d Y₁ π k μ := by
  obtain_dep ⟨L,B,p,F,V,g,W,K,Aₛ,dW,J,n,m,c₀,A,T₀,c₁,A',T₁,h,h',e,Y₂,T,j₂,D,u,a,frame,
    succ,hm,s₀,s₁,bh,bh',m₂,t₂,ej₂,kD,uU,normal,arr⟩ :=
    nm_first_next_l Z hw lim xκ src₀ t₀ dst ty first chart
  have ek := first.1.1.1.2 κ D k₁ kD κk
  have eu := first.1.1.1.2 U u μ₁ uU Uu
  subst D u
  have ord := first.ordinal_l Z hw t₀ ty src₀ dst κk oκ
  obtain_dep ⟨b,X₂,R₂,i,π₂,G,c₂,q,C,Q,s,ms,tS,ei,er,square,owned,rp,wf,wc,bj,read,_⟩ :=
    nm_tail_copy_l Z hw tx ty t₂ src dst m₂ ret ej₂ kk uu ord th cl normal
  exact_pack ⟨L,B,p,F,V,g,W,K,Aₛ,dW,J,n,m,c₀,A,T₀,c₁,A',T₁,h,h',e,Y₂,T,j₂,b,X₂,R₂,i,π₂,G,c₂,q,C,Q,s,
    frame,succ,hm,s₀,s₁,bh,bh',arr,m₂,t₂,ej₂,ms,tS,ei,er,square,owned,rp,wf,wc,bj,read⟩

end YesMetaZFC.SetTheory.LargeCardinal
