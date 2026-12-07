import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinLowImage
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNiceSet
import YesMetaZFC.SetTheory.HereditaryClosure

section _merged_0_PreparationWoodinForce
/-! # 首段原子力迫沿同一个 Woodin 嵌入运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原力迫公式已经在源模型内成立时，沿同一 Woodin 嵌入运输其全部参数。 -/
theorem co_woodin_force_l {ω δ L X R A V N S B i δ' : M.Domain}
    (hw : M.IsOmega ω) (strong : Wd_closed_strength_d Z ω δ L X R A V N S B i δ')
    (nx : Nonempty {a // M.mem a X}) (ny : Nonempty {a // M.mem a N})
    {P T z p : (rt_model_l X nx).Domain} {Q U w q : (rt_model_l N ny).Domain}
    (eP : Rd_entry_d P.val Q.val i) (eT : Rd_entry_d T.val U.val i)
    (ez : Rd_entry_d z.val w.val i) (ep : Rd_entry_d p.val q.val i)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ξ : Env (rt_model_l X nx) n) (η : Env (rt_model_l N ny) n)
    (entries : ∀ k, Rd_entry_d (ξ.bound k).val (η.bound k).val i) :
    Forces_d (rt_model_l X nx) P T z φ ξ p ↔ Forces_d (rt_model_l N ny) Q U w φ η q :=
  spred_source_l I Z hw strong.embedding nx ny (force_code_m φ) (force_code_closed_l φ closed)
    (fenv_l ξ P T z p) (fenv_l η Q U w q)
    (Fin.cases ep (Fin.cases ez (Fin.cases eT (Fin.cases eP entries))))

/-- 两边都按真实传递模型读取原子力迫。源内的两个实际名称及其隶属力迫随同一张嵌入图搬运。 -/
theorem co_woodin_mem_force_l {ω δ L X R A V N S B i δ' : M.Domain}
    (hw : M.IsOmega ω) (trans : M.TransitiveSet X)
    (strong : Wd_closed_strength_d Z ω δ L X R A V N S B i δ')
    (v w : Fin 5 → M.Domain) (edges : ∀ k, Rd_entry_d (v k) (w k) i)
    (ns : Name_d M (v 0) (v 3)) (nt : Name_d M (v 0) (v 4))
    (force : Mem_force_d M (v 0) (v 1) (v 0) (v 2) (v 3) (v 4)) :
    Name_d M (w 0) (w 3) ∧ Name_d M (w 0) (w 4) ∧
      Mem_force_d M (w 0) (w 1) (w 0) (w 2) (w 3) (w 4) := by
  obtain_dep ⟨_,_,mx,mn,map,zx,zn⟩ := strong.models
  let x (k : Fin 5) : {a // M.mem a X} := ⟨v k,map.1.1.input_mem_of_pairMember (edges k)⟩
  let y (k : Fin 5) : {a // M.mem a N} := ⟨w k,map.1.1.output_mem_of_pairMember (edges k)⟩
  let hx : Nonempty {a // M.mem a X} := ⟨x 0⟩
  let hy : Nonempty {a // M.mem a N} := ⟨y 0⟩
  let ξ : Env (rt_model_l X hx) 5 := ⟨x,fun _ => x 0⟩
  let η : Env (rt_model_l N hy) 5 := ⟨y,fun _ => y 0⟩
  let ZX := ZFC.models_zf_l (zx.membership_l I Z hw mx hx)
  let ZN := ZFC.models_zf_l (zn.membership_l I Z hw mn hy)
  have names (k : Fin 5) (n : Name_d M (v 0) (v k)) : Name_d M (w 0) (w k) := by
    let φ : Formula 1 5 := name_m (.bound 0) (.bound k)
    have src : Formula.satisfies ξ φ :=
      (name_sat_l (rt_model_l X hx) ZX.1 ξ (.bound 0) (.bound k)).mpr
        ((rt_name_iff_l Z trans hx ZX (B := x 0) (t := x k)).mp n)
    have dst := (spred_source_l I Z hw strong.embedding hx hy φ
      (name_m_freeClosed _ _ rfl rfl) ξ η edges).mp src
    exact (rt_name_iff_l Z strong.transitive hy ZN (B := y 0) (t := y k)).mpr
      ((name_sat_l (rt_model_l N hy) ZN.1 η (.bound 0) (.bound k)).mp dst)
  have ns' := names 3 ns
  have nt' := names 4 nt
  let φ : Formula 1 5 := mem_force_m (.bound 0) (.bound 1) (.bound 0) (.bound 2) (.bound 3) (.bound 4)
  have src : Formula.satisfies ξ φ :=
    (mem_force_sat_l (rt_model_l X hx) ZX.1 ξ (.bound 0) (.bound 1) (.bound 0) (.bound 2)
      (.bound 3) (.bound 4)).mpr ((rt_mem_force_iff_l Z trans hx ZX ns nt).mp force)
  have dst := (spred_source_l I Z hw strong.embedding hx hy φ
    (mem_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ξ η edges).mp src
  exact ⟨ns',nt',(rt_mem_force_iff_l Z strong.transitive hy ZN ns' nt').mpr
    ((mem_force_sat_l (rt_model_l N hy) ZN.1 η (.bound 0) (.bound 1) (.bound 0) (.bound 2)
      (.bound 3) (.bound 4)).mp dst)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationWoodinForce

section _merged_1_PreparationWoodinCollapse
/-! # Woodin 像偏序与地面实际 Lévy 坍缩一致 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 传递模型只需回收可数子集及其编号图，便与背景计算同一个坍缩。 -/
private theorem co_rt_lcoll_l {X : M.Domain} (tr : M.TransitiveSet X)
    (nx : Nonempty {a // M.mem a X}) (ZX : (rt_model_l X nx).Models ZF)
    {w k a B R : (rt_model_l X nx).Domain}
    (small : ∀ p, M.MemberSubset p X → M.CardinalLessOrEqual I p w.val →
      M.mem p X ∧ ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f p w.val) :
    Lcoll_on_d (kp_pair_l (ZF.modelsKP ZX)) w k a B R ↔ Lcoll_on_d I w.val k.val a.val B.val R.val := by
  let N := rt_model_l X nx
  let J := kp_pair_l (ZF.modelsKP ZX)
  have full (x : N.Domain) (y : M.Domain) : M.mem y x.val ↔ ∃ z : N.Domain, N.mem z x ∧ z.val = y :=
    ⟨fun h => ⟨⟨y,tr _ x.property y h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have pair x y (xX : M.mem x X) (yX : M.mem y X) :
      ∃ p, M.mem p X ∧ Pair_d M p x y := by
    obtain_dep ⟨p,hp⟩ := KP.exists_pair (ZF.modelsKP ZX) ⟨x,xX⟩ ⟨y,yX⟩
    exact ⟨p.val,p.property,image_pair_l (M := N) (N := M) Subtype.val full hp⟩
  have kp (p x y : N.Domain) : KPair_d N p x y ↔ KPair_d M p.val x.val y.val :=
    rt_kpair_l Z.1 (KP.exists_pair K) tr nx pair p x y
  have pairMem {x y : M.Domain} (xX : M.mem x X) (yX : M.mem y X) {p : M.Domain}
      (h : KPair_d M p x y) : M.mem p X := by
    obtain_dep ⟨q,hq⟩ := J.total ⟨x,xX⟩ ⟨y,yX⟩
    exact (kpair_unique_l M Z.1 ((kp q _ _).mp hq) h) ▸ q.property
  have entry := rt_entry_l tr nx Z.1
  have cond (p : N.Domain) : Lcoll_on_cond_d J w k a p ↔ Lcoll_on_cond_d I w.val k.val a.val p.val := by
    refine and_congr (rt_function_l tr nx Z.1 (KP.exists_pair K) pair p) (and_congr ?_ ?_)
    · constructor
      · intro h u y uy
        obtain_dep ⟨uX,yX⟩ := rd_entry_transitive_l tr p.property uy
        obtain_dep ⟨ξ,γ,c,hξ,hγ,hy⟩ := h ⟨u,uX⟩ ⟨y,yX⟩ ((entry _ _ p).mpr uy)
        exact_pack ⟨ξ.val,γ.val,(kp _ _ _).mp c,hξ,hγ,hy⟩
      · intro h u y uy
        obtain_dep ⟨ξ,γ,c,hξ,hγ,hy⟩ := h u.val y.val ((entry u y p).mp uy)
        let ξ' : N.Domain := ⟨ξ,tr _ a.property ξ hξ⟩
        let γ' : N.Domain := ⟨γ,tr _ k.property γ hγ⟩
        exact_pack ⟨ξ',γ',(kp u ξ' γ').mpr c,hξ,hγ,hy⟩
    · constructor
      · rintro ⟨f,inj⟩
        exact ⟨f.val,(rt_injection_l tr nx Z.1 (KP.exists_pair K) pair f p w).mp inj⟩
      · intro h
        obtain_dep ⟨_,f,fX,inj⟩ := small p.val (tr _ p.property) h
        exact ⟨⟨f,fX⟩,(rt_injection_l tr nx Z.1 (KP.exists_pair K) pair ⟨f,fX⟩ p w).mpr inj⟩
  have condMem {p} (hp : Lcoll_on_cond_d I w.val k.val a.val p) : M.mem p X := by
    apply (small p ?_ hp.2.2).1
    intro z hz
    obtain_dep ⟨u,y,code⟩ := hp.1.1 z hz
    obtain_dep ⟨ξ,γ,coords,hξ,hγ,hy⟩ := hp.2.1 u y ⟨z,code,hz⟩
    have ξX := tr _ a.property ξ hξ
    exact pairMem (pairMem ξX (tr _ k.property γ hγ) coords) (tr _ ξX y hy) code
  have sub (p q : N.Domain) : N.MemberSubset q p ↔ M.MemberSubset q.val p.val :=
    ⟨fun h x hx => h ⟨x,tr _ q.property x hx⟩ hx,fun h x hx => h x.val hx⟩
  constructor
  · intro h
    refine ⟨fun p => ⟨fun hp => ?_,fun hp => ?_⟩,fun z hz => ?_,fun p q => ⟨fun e => ?_,fun e => ?_⟩⟩
    · let p' : N.Domain := ⟨p,tr _ B.property p hp⟩
      exact (cond p').mp ((h.1 p').mp hp)
    · let p' : N.Domain := ⟨p,condMem hp⟩
      exact (h.1 p').mpr ((cond p').mpr hp)
    · obtain_dep ⟨p,q,hpq⟩ := h.2.1 ⟨z,tr _ R.property z hz⟩ hz
      exact ⟨p.val,q.val,(kp _ _ _).mp hpq⟩
    · obtain_dep ⟨pX,qX⟩ := rd_entry_transitive_l tr R.property e
      let p' : N.Domain := ⟨p,pX⟩
      let q' : N.Domain := ⟨q,qX⟩
      obtain_dep ⟨hp,hq,hsub⟩ := (h.2.2 p' q').mp ((entry p' q' R).mpr e)
      exact ⟨hp,hq,(sub p' q').mp hsub⟩
    · obtain_dep ⟨hp,hq,hsub⟩ := e
      let p' : N.Domain := ⟨p,tr _ B.property p hp⟩
      let q' : N.Domain := ⟨q,tr _ B.property q hq⟩
      exact (entry p' q' R).mp ((h.2.2 p' q').mpr ⟨hp,hq,(sub p' q').mpr hsub⟩)
  · intro h
    refine ⟨fun p => (h.1 p.val).trans (cond p).symm,fun z hz => ?_,fun p q => ?_⟩
    · obtain_dep ⟨p,q,hpq⟩ := h.2.1 z.val hz
      obtain_dep ⟨pX,qX⟩ := hpq.mem_l M tr z.property
      exact ⟨⟨p,pX⟩,⟨q,qX⟩,(kp z _ _).mpr hpq⟩
    · exact (entry p q R).trans ((h.2.2 p.val q.val).trans
        (and_congr_right fun _ => and_congr_right fun _ => (sub p q).symm))

/-- 同一强目标中的坍缩与背景的实际坍缩逐条件、逐加强关系相等。
    源端凭不可达秩界回收编号图，目标端凭同一强超幂的可数闭性回收。 -/
theorem co_woodin_lcoll_image_l {ω κ δ η L X T A V N S F i δ' B R : M.Domain}
    (CM : M.Models ZFC) (hw : M.IsOmega ω) (wκ : M.mem ω κ) (κδ : M.mem κ δ)
    (δη : M.mem δ η) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) η)
    (lim : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) η)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) η X)
    (strong : Wd_closed_strength_d (ZFC.models_zf_l CM) ω δ L X T A V N S F i δ')
    (col : Lcoll_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ δ B R)
    (ny : Nonempty {a // M.mem a N}) {C Q : (rt_model_l N ny).Domain}
    (eC : Rd_entry_d B C.val i) (eQ : Rd_entry_d R Q.val i) :
    Lcoll_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ δ' C.val Q.val ∧
    ∃ ZN : (rt_model_l N ny).Models ZF,
      ∃ w k a : (rt_model_l N ny).Domain, w.val = ω ∧ k.val = κ ∧ a.val = δ' ∧
        Lcoll_d (kp_pair_l (ZF.modelsKP ZN)) w k a C Q := by
  let hZ := ZFC.models_zf_l CM
  let hK := ZF.modelsKP hZ
  let J := kp_pair_l hK
  obtain_dep ⟨_,_,src,dst,map,zx,zn⟩ := strong.models
  have tr := v_transitive_l J rank
  have wδ := strong.critical.ordinal.transitive κ κδ ω wκ
  have ew := strong.critical.fixed ω wδ
  have ek := strong.critical.fixed κ κδ
  have wη := reg.isCardinal.1.transitive δ δη ω wδ
  let nx : Nonempty {x // M.mem x X} := ⟨⟨B,map.1.1.input_mem_of_pairMember eC⟩⟩
  let D := rt_model_l X nx
  let E := rt_model_l N ny
  let ZX := ZFC.models_zf_l (zx.membership_l J hZ hw src nx)
  let ZN := ZFC.models_zf_l (zn.membership_l J hZ hw dst ny)
  let w₀ : D.Domain := ⟨ω,map.1.1.input_mem_of_pairMember ew⟩
  let k₀ : D.Domain := ⟨κ,map.1.1.input_mem_of_pairMember ek⟩
  let a₀ : D.Domain := ⟨δ,strong.critical.source⟩
  let B₀ : D.Domain := ⟨B,map.1.1.input_mem_of_pairMember eC⟩
  let R₀ : D.Domain := ⟨R,map.1.1.input_mem_of_pairMember eQ⟩
  let w : E.Domain := ⟨ω,map.1.1.output_mem_of_pairMember ew⟩
  let k : E.Domain := ⟨κ,map.1.1.output_mem_of_pairMember ek⟩
  let a : E.Domain := ⟨δ',map.1.1.output_mem_of_pairMember strong.critical.image⟩
  have hX := ZFC.inaccessible_hereditary_l J CM hw wη reg lim rank
  have small : ∀ (p : M.Domain), M.MemberSubset p X → M.CardinalLessOrEqual J p ω →
      M.mem p X ∧ ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo J f p ω := by
    intro p px size
    have pX := ZFC.h_small_closed_l J CM hw reg wη hX px wη size
    obtain_dep ⟨f,inj⟩ := size
    obtain_dep ⟨Y,yX,py,wy⟩ := v_joint_bound_l J rank pX w₀.property
    refine ⟨pX,f,v_relation_mem_l J rank reg.isLimitOrdinal yX (fun z hz => ?_),inj⟩
    obtain_dep ⟨x,y,h⟩ := inj.1.1.1 z hz
    have edge : M.PairMember J x y f := ⟨z,h,hz⟩
    exact ⟨x,py x (inj.1.input_mem_of_pairMember edge),y,wy y (inj.1.output_mem_of_pairMember edge),h⟩
  have source : Lcoll_d (kp_pair_l (ZF.modelsKP ZX)) w₀ k₀ a₀ B₀ R₀ :=
    (co_rt_lcoll_l hZ tr nx ZX (w := w₀) (k := k₀) (a := a₀) (B := B₀) (R := R₀) small).mpr col
  let ρ : Env D 5 := ⟨Fin.cases w₀ (Fin.cases k₀ (Fin.cases a₀ (Fin.cases B₀ (fun _ => R₀)))),fun _ => w₀⟩
  let σ : Env E 5 := ⟨Fin.cases w (Fin.cases k (Fin.cases a (Fin.cases C (fun _ => Q)))),fun _ => w⟩
  let φ : Formula 1 5 := lcoll_on_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have sat : Formula.satisfies ρ φ := (lcoll_on_sat_l ZX.1 _ ρ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr source
  have target : Lcoll_d (kp_pair_l (ZF.modelsKP ZN)) w k a C Q :=
    (lcoll_on_sat_l ZN.1 _ σ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      ((spred_source_l J hZ hw strong.embedding nx ny φ (lcoll_on_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
        ρ σ (Fin.cases ew (Fin.cases ek (Fin.cases strong.critical.image (Fin.cases eC (fun _ => eQ)))))).mp sat)
  have same := (co_rt_lcoll_l hZ strong.transitive ny ZN (w := w) (k := k) (a := a) (B := C) (R := Q)
    (fun p sub size => strong.countable_l hw sub size)).mp target
  exact_pack ⟨same,ZN,w,k,a,rfl,rfl,rfl,target⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationWoodinCollapse
