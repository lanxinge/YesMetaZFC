import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpSource
import YesMetaZFC.Model.SetTheory.EM.RelativePointLayer
import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalChart
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 原单实数蓝图在正则长度上的实际相对层 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative LargeCardinal Ideal Stationary
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 同一实数蓝图的极限初段。初段枚举是原图的限制，整个传递层服从初段指标的大小界。 -/
noncomputable def Cl_real_short_d (ω B S β a Δ j : M.Domain) : Prop :=
  ∃ C L t c R J, Ja_value_d S a C ∧ M.TransitiveSet C ∧
    (∀ x, M.mem x a ↔ M.mem x C ∧ M.IsOrdinal x) ∧
    (∀ ν, M.IsInfiniteCardinal I ω ν → M.CardinalLessOrEqual I β ν → M.CardinalLessOrEqual I C ν) ∧
    M.IsSetBijectionFromTo I t β L ∧ M.IsIncreasingOrdinalSequence I t β ∧ M.IsRestrictionOf I t j β ∧
    Smem_d I c C R ∧ Bp_set_d I ω c C B B L J Δ ∧ Mc_indiscernible_d I ω c C B B L ∧
    ∃ nc : Nonempty {x // M.mem x C}, (rt_model_l C nc).Models ZFC

/-- 原测度源、其枚举及短项截口保留在同一份实际决定表上。 -/
noncomputable def Cl_real_windows_d (ω B κ δ Δ j X : M.Domain) : Prop :=
  ∃ c R e H J, Ep_window_source_d Z ω c X B κ e H R ∧
    Bp_set_d I ω c X B B H J Δ ∧ M.CardinalLessOrEqual I B ω ∧
    Ep_ordinal_windows_d Z ω c X B B δ e j

/-- 坍塌真实内部项商并固定根实码的种子。原正则长度也是相对层号和完整序数高度。
    同一实际图把短层的连续不可分辨元送到源中具有 ZFC 相对层的点。 -/
theorem cl_real_collapse_l {ω x B S κ δ : M.Domain} (hw : M.IsOmega ω) (acc : Acc M.mem ω)
    (real : Fn0_d ω ω x) (single : ∀ y, M.mem y B ↔ y = x) (tc : Tc_d B S)
    (meas : Measurable_d I κ) (reg : M.IsRegularCardinal I δ) (above : M.mem ω δ) (δκ : M.MemberSubset δ κ) :
    ∃ Δ C K j X k,
      Cr_long_d CM ω B (fun a => M.mem a Δ) ∧ Cr_sharp_at_d Z ω B δ Δ K j ∧ Ja_value_d S δ C ∧
      (∀ a, M.mem a δ ↔ M.mem a C ∧ M.IsOrdinal a) ∧
      M.IsSetBijectionFromTo I j δ K ∧ M.IsNormalOrdinalSequence I j δ ∧ Oc_club_d δ K ∧
      (∀ β a ν, M.IsLimitOrdinal β → Rd_entry_d β a j → M.IsInfiniteCardinal I ω ν →
        M.CardinalLessOrEqual I β ν → M.CardinalLessOrEqual I a ν) ∧
      (∀ β a, M.IsLimitOrdinal β → M.MemberSubset ω β → Rd_entry_d β a j → Cl_real_short_d CM ω B S β a Δ j) ∧
      Cl_real_windows_d CM ω B κ δ Δ j X ∧
      M.IsSetInjectionFromTo I k C X ∧ Rd_entry_d S S k ∧
      (∀ y, M.mem y S → Rd_entry_d y y k) ∧
      ∃ nc : Nonempty {x // M.mem x C}, ∃ nx : Nonempty {x // M.mem x X},
        (rt_model_l C nc).Models ZFC ∧ (rt_model_l X nx).Models ZFC ∧
        (∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
          (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ)) ∧
        ∀ a, M.mem a K → ∃ Y, Ja_value_d S a Y ∧
          (∀ y, M.mem y a ↔ M.mem y Y ∧ M.IsOrdinal y) ∧
          ∃ ny : Nonempty {y // M.mem y Y}, (rt_model_l Y ny).Models ZFC := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨X,_,cutX,c,R,U,H,e,_,_,T,_,_,Cf,Qf,_,_,Tf,J,_,_,Δ,src,weak,family,bp,ind,tr,sub,seed,nx,s,
    sS,all,zX,small,measure,large,en,inc,levels,ready,long,_⟩ := cl_real_measured_l CM hw real single tc meas
  have z := ZFC.models_zf_l zX
  have ord := meas.1.1
  have cap := measure.ultra.1.1 H large
  have ωX := sub ω (δκ ω above)
  have top : ¬ M.mem κ X := fun h => KP.mem_irrefl_d kp κ ((cutX κ).mpr ⟨h,ord⟩)
  have standard := (std_omega_acc_iff_l (ZF.modelsKP Z) hw).mp acc
  have cover := ja_rt_singleton_ob_l Z hw real single tc tr z ωX weak.point s sS all
  obtain_dep ⟨K,C₀,T₀,L,V,P₀,D₀,f₀,O,E,F,g,j,E₀,q,Q,v,R₀,init,res,seeds,flat,quo,os,_,_,gb,gm,js,jb,normal,club,short,budget⟩ :=
    ep_height_l Z hw ord above reg δκ above small src tr sub top seed weak.point measure large ready en inc
  have hL : M.MemberSubset L H := fun x hx => ((init x).mp hx).elim fun i hi => en.1.1.output_mem_of_pairMember hi.2
  have lκ : M.MemberSubset L κ := fun x hx => cap x (hL x hx)
  obtain_dep ⟨C,f,k,iso,kf,chart,range,km,nc,zC,elem⟩ := bq_singleton_collapse_l Z hw ord src tr sub seed
    weak family bp ind hL lκ single z cover standard flat seeds quo
  have xval : ∃ a, Rd_entry_d a x k := (range x).mpr
    (flat.seed_l Z hw src tr ((seeds x).mpr (Or.inl ((single x).mpr rfl))))
  have fixed := er_singleton_seed_l Z tc hw real single tr iso.transitive ωX weak.point z kf km elem standard xval
  have sEq : (⟨S,kf.1.output_mem_of_pairMember fixed.1⟩ : (rt_model_l X nx).Domain) = s := Subtype.ext sS.symm
  obtain_dep ⟨α,oa,cut,lev⟩ := er_relative_cut_l Z iso.transitive (ZFC.models_zf_l zC) z kf.1 elem fixed.1 (sEq.symm ▸ all)
  have ordK a b := er_ordinal_l Z iso.transitive tr kf.1 elem (a := a) (x := b)
  have oRange x : M.mem x O ↔ M.IsOrdinal x ∧ ∃ a, Rd_entry_d a x k := by
    refine (os x).trans (and_congr_right fun _ => ⟨?_,?_⟩)
    · rintro ⟨a,ax⟩
      obtain_dep ⟨b,_,ab⟩ := iso.function.2.1 a (quo.values.bound_l ax).1
      exact ⟨b,(chart b x).mpr ⟨a,ab,ax⟩⟩
    · rintro ⟨b,bx⟩
      obtain_dep ⟨a,_,ax⟩ := (chart b x).mp bx
      exact ⟨a,ax⟩
  obtain_dep ⟨ad,ordGraph⟩ := er_height_from_order_l Z kf km ordK oa reg.isCardinal.1 cut oRange gb gm
  have lift a (ha : M.mem a K) : ∃ b, M.mem b H ∧ Rd_entry_d a b k := by
    obtain_dep ⟨i,_,ia⟩ := jb.2 a ha
    obtain_dep ⟨b,ib,ba⟩ := (js i a).mp ia
    have bH := en.1.1.output_mem_of_pairMember ((res.2 i b).mp ib).2
    obtain_dep ⟨ob,h,hb⟩ := (oRange b).mp (gb.1.1.input_mem_of_pairMember ba)
    have eq := gb.1.1.1.2 b h a (ordGraph h b hb ((ordK h b hb).mpr ob)) ba
    exact ⟨b,bH,eq ▸ hb⟩
  obtain ⟨t⟩ := nc
  obtain_dep ⟨d,Rc,ps,ms⟩ := smdl_membership_l I Z ⟨t.val,t.property⟩
  let ss : Smem_d I d C Rc := ⟨ps,ms⟩
  have bpC := bp_elementary_rebase_l Z ss src iso.transitive tr elem kf km hw standard
    (fixed.2 B tc.2.1) (fun x hx => fixed.2 x (tc.1 B tc.2.1 x hx)) ord cap bp ind family
    jb.1.1 normal.1 (reg.isCardinal.1.transitive ω above) lift
  have at₀ : Cr_sharp_at_d Z ω B δ Δ K j := ⟨S,C,d,Rc,J,hw,above,tc,
    (fun y hy => (single y).mp hy ▸ real),⟨x,(single x).mpr rfl⟩,ad ▸ lev,ss,
    ⟨Cf,Qf,Tf,family.codes,family.params,family.labels,family.domain⟩,club,jb.1.1,normal.1,bpC.1,bpC.2⟩
  have sized β a ν (bl : M.IsLimitOrdinal β) (edge : Rd_entry_d β a j) (inf : M.IsInfiniteCardinal I ω ν)
      (bν : M.CardinalLessOrEqual I β ν) : M.CardinalLessOrEqual I a ν := by
    obtain_dep ⟨f,hf⟩ := small
    obtain_dep ⟨g,hg⟩ := inf.2
    exact budget β a ν bl edge inf (ZF.exists_compositionInjection Z I hf hg) bν
  have windows := ep_ordinal_windows_l Z reg.isCardinal.1 δκ inc res gb gm js jb short
  refine_pack ⟨Δ,C,K,j,X,k,long,at₀,ad ▸ lev,ad ▸ cut,jb,normal,club,sized,?_,
    ⟨c,R,e,H,J,⟨src,tr,weak.point,seed,fun y hy => sub y (cap y hy),cap,en,inc,ind⟩,bp,small,windows⟩,
    kf,fixed.1,fixed.2,⟨t⟩,nx,zC,zX,@elem,?_⟩
  · intro β a bl wβ βa
    obtain_dep ⟨b,βb,ba⟩ := (js β a).mp βa
    obtain_dep ⟨L',V',P',D',f',E',init',eb',seeds',flat',shortCut⟩ := short β b bl βb
    have lH : M.MemberSubset L' H := fun x hx => ((init' x).mp hx).elim fun i hi => en.1.1.output_mem_of_pairMember hi.2
    obtain_dep ⟨A,q,Q,v,R',quo'⟩ := et_quotient_exists_l Z (fn0_of_function_l kp flat'.graph) R
    obtain_dep ⟨Y,f',k',iso',kf',_,range',km',ny,zY,elem'⟩ := bq_singleton_collapse_l Z hw ord src tr sub seed
      weak family bp ind lH (fun x hx => cap x (lH x hx)) single z cover standard flat' seeds' quo'
    have xval' := (range' x).mpr (flat'.seed_l Z hw src tr ((seeds' x).mpr (Or.inl ((single x).mpr rfl))))
    have fixed' := er_singleton_seed_l Z tc hw real single tr iso'.transitive ωX weak.point z kf' km' elem' standard xval'
    have sEq' : (⟨S,kf'.1.output_mem_of_pairMember fixed'.1⟩ : (rt_model_l X nx).Domain) = s := Subtype.ext sS.symm
    obtain_dep ⟨η,oη,ycut,ylev⟩ := er_relative_cut_l Z iso'.transitive (ZFC.models_zf_l zY) z
      kf'.1 elem' fixed'.1 (sEq'.symm ▸ all)
    obtain_dep ⟨P,ps⟩ := KP.intersection_exists_d kp O b
    obtain_dep ⟨h,hs⟩ := ZF.exists_restriction Z I g P
    have hh := hs.isSetFunctionFromTo gb.1.1 (fun y hy => ((ps y).mp hy).1)
    have ha : M.IsSetFunctionFromTo I h P a := ⟨hh.1,hh.2.1,fun y hy => (hh.2.2 y hy).imp fun ξ hξ =>
      ⟨(gm y b ξ a ((hs.2 y ξ).mp hξ.2).2 ba).mp ((ps y).mp hy).2,hξ.2⟩⟩
    have hb : M.IsSetBijectionFromTo I h P a := ⟨⟨ha,fun y z₀ ξ hy hz =>
      gb.1.2 y z₀ ξ ((hs.2 y ξ).mp hy).2 ((hs.2 z₀ ξ).mp hz).2⟩,fun ξ hξ => by
        obtain_dep ⟨y,hy,yξ⟩ := gb.2 ξ (reg.isCardinal.1.transitive a (gb.1.1.output_mem_of_pairMember ba) ξ hξ)
        have q := (ps y).mpr ⟨hy,(gm y b ξ a yξ ba).mpr hξ⟩
        exact ⟨y,q,(hs.2 y ξ).mpr ⟨q,yξ⟩⟩⟩
    have oR y : M.mem y P ↔ M.IsOrdinal y ∧ ∃ u, Rd_entry_d u y k' :=
      (ps y).trans ((shortCut y).symm.trans (and_congr_right fun _ => (range' y).symm))
    have ord' u y := er_ordinal_l Z iso'.transitive tr kf'.1 elem' (a := u) (x := y)
    obtain_dep ⟨eq,ordGraph'⟩ := er_height_from_order_l Z kf' km' ord' oη (reg.isCardinal.1.mem (gb.1.1.output_mem_of_pairMember ba))
      ycut oR hb (fun x y ξ ζ hx hy => gm x y ξ ζ ((hs.2 x ξ).mp hx).2 ((hs.2 y ζ).mp hy).2)
    have sized' ν (inf : M.IsInfiniteCardinal I ω ν) (bν : M.CardinalLessOrEqual I β ν) :
        M.CardinalLessOrEqual I Y ν := by
      obtain_dep ⟨p,ip,_⟩ := ZF.exists_inverseBijectionWithPairs Z I eb'
      obtain_dep ⟨r,ir⟩ := bν
      obtain ⟨s,is₀⟩ := small
      obtain_dep ⟨w,iw⟩ := inf.2
      have sv := ZF.infinite_union_two_l I Z hw inf (ZF.exists_compositionInjection Z I is₀ iw)
        (ZF.exists_compositionInjection Z I ip.1 ir) seeds'
      obtain_dep ⟨W,wr⟩ := ZF.exists_range_of_setFunction Z I flat'.graph.1 flat'.graph.2.1
      obtain_dep ⟨m,im⟩ := flat'.range_bound_l Z hw inf sv wr
      have fk : M.IsSetInjectionFromTo I k' Y W := ⟨⟨kf'.1.1,kf'.1.2.1,fun u hu =>
        (kf'.1.2.2 u hu).imp fun y hy => ⟨(wr y).mpr ((range' y).mp ⟨u,hy.2⟩),hy.2⟩⟩,kf'.2⟩
      exact ZF.exists_compositionInjection Z I fk im
    have βδ := jb.1.1.input_mem_of_pairMember βa
    obtain_dep ⟨t,ts⟩ := ZF.exists_restriction Z I j β
    have tf := ts.isSetFunctionFromTo jb.1.1 (reg.isCardinal.1.transitive β βδ)
    obtain ⟨L₀,lr⟩ := ZF.exists_range_of_setFunction Z I tf.1 tf.2.1
    have tb : M.IsSetBijectionFromTo I t β L₀ := ⟨⟨⟨tf.1,tf.2.1,fun i hi => (tf.2.2 i hi).imp fun y hy =>
      ⟨(lr y).mpr ⟨i,hy.2⟩,hy.2⟩⟩,fun i j y hi hj => jb.1.2 i j y ((ts.2 i y).mp hi).2 ((ts.2 j y).mp hj).2⟩,
      fun y hy => ((lr y).mp hy).imp fun i iy => ⟨tf.input_mem_of_pairMember iy,iy⟩⟩
    have ti : M.IsIncreasingOrdinalSequence I t β := ⟨⟨⟨bl.1,tf.1,tf.2.1⟩,fun i hi y iy =>
      normal.1.1.2 i (reg.isCardinal.1.transitive β βδ i hi) y ((ts.2 i y).mp iy).2⟩,fun i hi j hj ij x y ix jy =>
      normal.1.2 i (reg.isCardinal.1.transitive β βδ i hi) j (reg.isCardinal.1.transitive β βδ j hj)
        ij x y ((ts.2 i x).mp ix).2 ((ts.2 j y).mp jy).2⟩
    have lift' u (hu : M.mem u L₀) : ∃ y, M.mem y H ∧ Rd_entry_d u y k' := by
      obtain_dep ⟨i,hi,iu⟩ := tb.2 u hu
      obtain_dep ⟨y,iy,yu⟩ := (js i u).mp ((ts.2 i u).mp iu).2
      have ie := ((res.2 i y).mp iy).2
      have yH := en.1.1.output_mem_of_pairMember ie
      have yb := inc.2 i (en.1.1.input_mem_of_pairMember ie) β (en.1.1.input_mem_of_pairMember ((res.2 β b).mp βb).2)
        hi y b ie ((res.2 β b).mp βb).2
      have yp := (ps y).mpr ⟨gb.1.1.input_mem_of_pairMember yu,yb⟩
      obtain_dep ⟨oy,u',uy⟩ := (oR y).mp yp
      have e := gb.1.1.1.2 y u' u ((hs.2 y u').mp (ordGraph' u' y uy ((ord' u' y uy).mpr oy))).2 yu
      exact ⟨y,yH,e ▸ uy⟩
    obtain ⟨p⟩ := ny
    obtain_dep ⟨c',R',struct,mem⟩ := smdl_membership_l I Z ⟨p.val,p.property⟩
    let src' : Smem_d I c' Y R' := ⟨struct,mem⟩
    have bp' := bp_elementary_rebase_l Z src' src iso'.transitive tr elem' kf' km' hw standard
      (fixed'.2 B tc.2.1) (fun x hx => fixed'.2 x (tc.1 B tc.2.1 x hx)) ord cap bp ind family tb.1.1 ti wβ lift'
    exact_pack ⟨Y,L₀,t,c',R',J,eq ▸ ylev,iso'.transitive,eq ▸ ycut,sized',tb,ti,ts,src',bp'.1,bp'.2,⟨p⟩,zY⟩
  · intro a ha
    obtain_dep ⟨b,bH,ab⟩ := lift a ha
    obtain_dep ⟨Y,y,cutY,ny,zY⟩ := levels b bH
    exact er_point_layer_l Z tc.1 iso.transitive tr (ZFC.models_zf_l zC) z kf.1 elem fixed.1 ab y cutY zY

end YesMetaZFC.SetTheory.Pmax
