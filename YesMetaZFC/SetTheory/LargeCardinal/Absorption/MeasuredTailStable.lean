import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailHeight
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLow

section _merged_0_MeasuredTailFibers
/-! # 低秩值域的正规测度纤维 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_small_fibers_d / nm_small_fibers_m (D U V) in M :=
  ⟪∀ x ∈ V, ∀ f, (∃ C, fn0_sat_l(D,C,f)) → ∀ B ∈ U,
    (∀ a ∈ B, ∃ y ∈ x, esp_entry(a,y,f)) → ∃ y ∈ x, ∃ A ∈ U, ∀ a ∈ A, esp_entry(a,y,f)⟫

/-- 在真实秩层内，临界点下每个集合中的测度一值域可缩为单个值。
全部纤维见证从同一个原正规测度中取得。 -/
theorem nm_fibers_ground_l (hZFC : M.Models ZFC)
    {ω κ U V Y c R : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ) (oκ : M.IsOrdinal κ)
    (rank : V_d I κ V) (measure : Nm_measure_d κ U)
    (ty : M.TransitiveSet Y) (src : Smem_d I c Y R)
    {D U₁ V₁ : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (dκ : D.val = κ) (uU : U₁.val = U) (vV : V₁.val = V) :
    Nm_small_fibers_d D U₁ V₁ := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  have ex := smem_ext_l I src.1 src.2 ty Z.1
  have mem := smem_member_l I src.1 src.2
  have rd (a b f : N.Domain) : Rd_entry_d a b f ↔ Rd_entry_d a.val b.val f.val :=
    (rf_val_native_l I src.1.2.1 ex a b f).symm.trans (rf_val_mem_l I Z.1 ty src f.property)
  intro x hx f hf B hB pred
  have ⟨C,fn⟩ := hf
  let ρ : Env N 3 := ⟨Fin.cases D (Fin.cases C (fun _ => f)),fun _ => D⟩
  have df : Fn0_d κ C.val f.val := dκ ▸ ((smem_delta_image_l I src ty (fn0_delta_l .newest (.bound 1) (.bound 2)) ρ).trans
    (fn0_sat_l Z.1 _ _ _ _)).mp ((fn0_sat_l ex ρ _ _ _).mpr fn)
  let g : Nu_rep_m I κ := ⟨f.val,(fn0_function_l (ZF.modelsKP Z) df).1,(fn0_function_l (ZF.modelsKP Z) df).2.1⟩
  obtain_dep ⟨t,ct⟩ := nu_const_exists_l I Z (κ := κ) x.val
  have xp : M.mem x.val V := vV ▸ (mem x V₁).mp hx
  have BU : M.mem B.val U := uU ▸ (mem B U₁).mp hB
  have large : Nu_mem_d I U g t := ⟨B.val,BU,fun a ha => by
    let a₀ : N.Domain := ⟨a,ty B.val B.property a ha⟩
    obtain_dep ⟨y,hy,ay⟩ := pred a₀ ((mem a₀ B).mpr ha)
    exact ⟨y.val,x.val,(rd a₀ y f).mp ay,ct a (measure.ultra.1.1 B.val BU a ha),(mem y x).mp hy⟩⟩
  obtain_dep ⟨y,hy,q,cq,eq⟩ := (nu_rank_pred_l Z hZFC hw wκ oκ measure.ultra measure.nonprincipal measure.complete
    rank xp ⟨t,ct,rfl⟩ _).mp ((nu_class_member_l I measure.ultra.1 g t).mpr large)
  obtain_dep ⟨A,hA,val⟩ := (nu_class_eq_l I measure.ultra.1 g q).mp eq.symm
  let y₀ : N.Domain := ⟨y,ty x.val x.property y hy⟩
  have Aᵤ : M.mem A U₁.val := uU.symm ▸ hA
  let A₀ : N.Domain := ⟨A,ty U₁.val U₁.property A Aᵤ⟩
  refine ⟨y₀,(mem y₀ x).mpr hy,A₀,(mem A₀ U₁).mpr Aᵤ,fun a ha => ?_⟩
  have ha' := (mem a A₀).mp ha
  obtain_dep ⟨v,w,av,aw,eq⟩ := val a.val ha'
  have wy := q.function.2 a.val w y aw (cq a.val (measure.ultra.1.1 A hA a.val ha'))
  have row : Rd_entry_d a.val y f.val := (eq.trans wy) ▸ av
  exact (rd a y₀ f).mpr row

/-- 低秩纤维性质是原成员语言的全称句，沿同一正规序数图的常值映射传递。 -/
theorem nm_fibers_map_l {ω c d X R Y S j : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S)
    (map : Smap_d I ω c d X Y j)
    {D U V : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    {D' U' V' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (dd : Rd_entry_d D.val D'.val j) (uu : Rd_entry_d U.val U'.val j) (vv : Rd_entry_d V.val V'.val j) :
    Nm_small_fibers_d D U V ↔ Nm_small_fibers_d D' U' V' := by
  let ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 3 :=
    ⟨Fin.cases D (Fin.cases U (fun _ => V)),fun _ => V⟩
  let η : Env (smdl_structure_l I (R := S) dst.1.2.1) 3 :=
    ⟨Fin.cases D' (Fin.cases U' (fun _ => V')),fun _ => V'⟩
  let φ : Formula 1 3 := nm_small_fibers_m .newest (.bound 1) (.bound 2)
  exact (nm_small_fibers_sat_l (smem_ext_l I src.1 src.2 tx Z.1) ρ _ _ _).symm.trans
    ((smap_source_l I Z hw src.1 dst.1 map φ (nm_small_fibers_m_freeClosed _ _ _ rfl rfl rfl)
      ρ η (Fin.cases dd (Fin.cases uu (fun _ => vv)))).trans
      (nm_small_fibers_sat_l (smem_ext_l I dst.1 dst.2 ty Z.1) η _ _ _))

/-- 在传递源中直接使用已经搬运的低秩纤维性质。 -/
theorem nm_fibers_use_l {c X R f x B : M.Domain} (tx : M.TransitiveSet X) (src : Smem_d I c X R)
    {D U V : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (fibers : Nm_small_fibers_d D U V) (hf : Sfun_d X D.val f) (hx : M.mem x V.val) (hB : M.mem B U.val)
    (pred : ∀ a, M.mem a B → ∃ y, M.mem y x ∧ Rd_entry_d a y f) :
    ∃ y A, M.mem y x ∧ M.mem A U.val ∧ ∀ a, M.mem a A → Rd_entry_d a y f := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let t : N.Domain := ⟨x,tx V.val V.property x hx⟩
  let b : N.Domain := ⟨B,tx U.val U.property B hB⟩
  let g : N.Domain := ⟨f,hf.1⟩
  have ex := smem_ext_l I src.1 src.2 tx Z.1
  have mem := smem_member_l I src.1 src.2
  have rd (a b f : N.Domain) : Rd_entry_d a b f ↔ Rd_entry_d a.val b.val f.val :=
    (rf_val_native_l I src.1.2.1 ex a b f).symm.trans (rf_val_mem_l I Z.1 tx src f.property)
  have sg := (rf_fun_native_l I src.1.2.1 ex D g).mp ((rf_fun_mem_l I Z.1 tx src D.property).mpr hf)
  obtain_dep ⟨y,hy,A,hA,eq⟩ := fibers t ((mem t V).mpr hx) g sg b ((mem b U).mpr hB) (fun a ha => by
    obtain_dep ⟨z,hz,az⟩ := pred a.val ((mem a b).mp ha)
    let z₀ : N.Domain := ⟨z,tx t.val t.property z hz⟩
    exact ⟨z₀,(mem z₀ t).mpr hz,(rd a z₀ g).mpr az⟩)
  exact ⟨y.val,A.val,(mem y t).mp hy,(mem A U).mp hA,fun a ha => by
    let a₀ : N.Domain := ⟨a,tx A.val A.property a ha⟩
    exact (rd a₀ y g).mp (eq a₀ ((mem a₀ A).mpr ha))⟩

/-- 若种子的函数值属于某旧集合的像，旧模型中实际存在取值落在该集合的测度一集。 -/
theorem nm_seed_member_set_l {ω c d X R Y S j D D' u a f f' x x' y : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (theory : Sc_theory_d I ω X R) (dd : Rd_entry_d D D' j) (ad : M.mem a D')
    (trace : Ed_filter_d I j a D u) (ff : Rd_entry_d f f' j) (xx : Rd_entry_d x x' j)
    (ay : Rd_entry_d a y f') (yx : M.mem y x') :
    ∃ B, M.mem B u ∧ ∀ v, M.mem v B → ∃ y, M.mem y x ∧ Rd_entry_d v y f := by
  let φ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))}
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => f),fun _ => x⟩
  have sat a : φ.denote ρ a ↔ ∃ y, M.mem y x ∧ Rd_entry_d a y f := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨B,hB,read⟩ := sc_separate_source_l I Z hw tx src theory φ (by
    simp only [schema_read,φ]
    exact .existsMem _ (rd_entry0_delta_l ..)) ρ
    (Fin.cases (map.1.1.input_mem_of_pairMember xx) (fun _ => map.1.1.input_mem_of_pairMember ff))
    (map.1.1.input_mem_of_pairMember dd)
  obtain_dep ⟨B',_,BB'⟩ := map.1.1.2.2 B hB
  let ψ : Formula 1 4 := Formula.forallMem (.bound 3) (.iff (.mem .newest (.bound 1))
    (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 4))))
  have tr := smap_delta_l I Z hw tx ty src dst map ψ (by
    simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed])
    (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))
    ⟨Fin.cases B (Fin.cases x (Fin.cases f (fun _ => D))),fun _ => D⟩
    ⟨Fin.cases B' (Fin.cases x' (Fin.cases f' (fun _ => D'))),fun _ => D'⟩
    (Fin.cases BB' (Fin.cases xx (Fin.cases ff (fun _ => dd))))
  simp only [ψ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1] at tr
  have field : ∀ v, M.mem v D → (M.mem v B ↔ ∃ y, M.mem y x ∧ Rd_entry_d v y f) :=
    fun v hv => (read v).trans ((and_iff_right hv).trans (sat v))
  exact ⟨B,(trace B).mpr ⟨fun v hv => ((read v).mp hv).1,B',BB',((tr.mp field) a ad).mpr ⟨y,yx,ay⟩⟩,
    fun v hv => (sat v).mp ((read v).mp hv).2⟩

/-- 旧函数在测度一集上的常值等式，经同一个派生种子读取。 -/
theorem nm_seed_fiber_value_l {ω c d X R Y S j D u a f f' x x' C : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (trace : Ed_filter_d I j a D u) (ff : Rd_entry_d f f' j) (xx : Rd_entry_d x x' j)
    (hC : M.mem C u) (fiber : ∀ v, M.mem v C → Rd_entry_d v x f) :
    Rd_entry_d a x' f' := by
  obtain_dep ⟨_,C',cc,ac⟩ := (trace C).mp hC
  let φ : Formula 1 3 := Formula.forallMem .newest (rd_entry0_m .newest (.bound 2) (.bound 3))
  have tr := smap_delta_l I Z hw tx ty src dst map φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (rd_entry0_delta_l ..)) ⟨Fin.cases C (Fin.cases x (fun _ => f)),fun _ => C⟩
    ⟨Fin.cases C' (Fin.cases x' (fun _ => f')),fun _ => C'⟩ (Fin.cases cc (Fin.cases xx (fun _ => ff)))
  simp only [φ,Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1] at tr
  exact tr.mp fiber a ac

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasuredTailFibers

section _merged_1_MeasuredTailStable
/-! # 正规尾迭代保留原低秩对象的全部前驱 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原低秩对象的一个成员若在下一返回像出现，已由上一步的常值给出。 -/
theorem nm_tail_low_step_l
    {ω κ ℓ U c Y R L B p G V g W T A d J i j K U₀ V₀ a P Q x y : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ℓ) (oκ : M.IsOrdinal κ)
    (src : Smem_d I c Y R) (ty : M.TransitiveSet Y)
    (target : Nm_tail_frame_d Z ω κ ℓ U c Y L B p G V g W T A d J)
    {Dₛ Uₛ Vₛ : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (dκ : Dₛ.val = κ) (uU : Uₛ.val = U) (vf : Rd_entry_d Vₛ.val V₀ J)
    (small : Nm_small_fibers_d Dₛ Uₛ Vₛ) (th : Sc_theory_d I ω Y R)
    (kJ : Rd_entry_d κ K J) (uJ : Rd_entry_d U U₀ J) (av : Rd_entry_d i a A)
    (hi : M.mem i ℓ) (hj : M.mem j ℓ) (js : M.SuccessorOf j i)
    (old : Nm_return_range_d I ω d W P) (inside : ∀ z, M.mem z P → ∃ b, Rd_entry_d b i p ∧ Rd_entry_d b z g)
    (kP : M.mem K P) (uP : M.mem U₀ P) (vP : M.mem V₀ P)
    (ev : Nm_tail_eval_d W K a P Q) (xP : M.mem x P) (xV : M.mem x V₀) (yQ : M.mem y Q) (yx : M.mem y x) :
    M.mem y P := by
  let kp := ZF.modelsKP Z
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tw,_,_,_,_,_,_,_,_,_,_,_,_⟩ := target.frame
  obtain_dep ⟨c₀,Y₀,R₀,c₁,Y₁,R₁,k,l₀,l₁,D,U₁,s,m₀,t₀,m₁,t₁,ek,el₀,el₁,ord,dK,uK,sa,normal,move,range,_,J₀,eJ,dd,uu,leg⟩ :=
    nm_target_edge_l Z hw lim.1 oκ (dκ ▸ Dₛ.property) src ty target hi hj js kJ uJ av
  obtain_dep ⟨b,X,Rₛ,r,mX,tX,er,rr⟩ := old
  obtain_dep ⟨π,eπ,_,pr⟩ := nm_range_factor_l Z er el₀ rr (fun z hz => (range z).mpr (inside z hz))
  have pull z w (zw : Rd_entry_d z w l₀) (hw : M.mem w P) : ∃ v, Rd_entry_d v z π := by
    obtain_dep ⟨v,z',vz',z'w⟩ := (pr w).mp hw
    exact ⟨v,el₀.1.2 z' z w z'w zw ▸ vz'⟩
  obtain_dep ⟨V₁,_,vv⟩ := eJ.1.1.2.2 Vₛ.val Vₛ.property
  have vV := leg Vₛ.val V₁ V₀ vv vf
  obtain_dep ⟨D',dD⟩ := pull D K dK kP
  obtain_dep ⟨u,uU'⟩ := pull U₁ U₀ uK uP
  obtain_dep ⟨V',vV'⟩ := pull V₁ V₀ vV vP
  let k₀ : (smdl_structure_l I (R := R₀) m₀.1.2.1).Domain := ⟨D,el₀.1.1.input_mem_of_pairMember dK⟩
  let u₀ : (smdl_structure_l I (R := R₀) m₀.1.2.1).Domain := ⟨U₁,el₀.1.1.input_mem_of_pairMember uK⟩
  let v₀ : (smdl_structure_l I (R := R₀) m₀.1.2.1).Domain := ⟨V₁,el₀.1.1.input_mem_of_pairMember vV⟩
  have prop := (nm_fibers_map_l Z hw ty t₀ src m₀ eJ (D' := k₀) (U' := u₀) (V' := v₀)
    (dκ.symm ▸ dd) (uU.symm ▸ uu) vv).mp small
  let k₁ : (smdl_structure_l I (R := Rₛ) mX.1.2.1).Domain := ⟨D',eπ.1.1.input_mem_of_pairMember dD⟩
  let u₁ : (smdl_structure_l I (R := Rₛ) mX.1.2.1).Domain := ⟨u,eπ.1.1.input_mem_of_pairMember uU'⟩
  let v₁ : (smdl_structure_l I (R := Rₛ) mX.1.2.1).Domain := ⟨V',eπ.1.1.input_mem_of_pairMember vV'⟩
  have propₛ := (nm_fibers_map_l Z hw tX t₀ mX m₀ eπ (D := k₁) (U := u₁) (V := v₁)
    (D' := k₀) (U' := u₀) (V' := v₀) dD uU' vV').mpr prop
  have thW := th.map_l I Z hw src.1 target.terminal.1 target.origin
  have thX := thW.pull_l I Z hw mX.1 target.terminal.1 er
  obtain_dep ⟨_,f,fP,⟨C,cW,ff⟩,ay⟩ := (ev y).mp yQ
  obtain_dep ⟨f₀,f₁,ff₀,ff₁⟩ := (pr f).mp fP
  have sfW : Sfun_d W K f := ⟨el₀.1.1.output_mem_of_pairMember ff₁,C,cW,ff⟩
  have sf₁ := (nm_tail_sfun_l Z hw t₀ tw m₀ target.terminal el₀ dK ff₁).mpr sfW
  have sf₀ := (nm_tail_sfun_l Z hw tX t₀ mX m₀ eπ dD ff₀).mpr sf₁
  obtain_dep ⟨x₀,x₁,xx₀,xx₁⟩ := (pr x).mp xP
  have xV₀ := (eπ.member_l I Z hw mX m₀ xx₀ vV').mpr
    ((el₀.member_l I Z hw m₀ target.terminal xx₁ vV).mpr xV)
  obtain_dep ⟨tr,D₂,d₂,ad,_⟩ := normal
  obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
  have emb : Spred_emb_d I ω Y₀ o Y₁ o k := ⟨c₀,R₀,c₁,R₁,m₀.empty_pred_l I empty,m₁.empty_pred_l I empty,ek⟩
  obtain_dep ⟨y₁,hy₁,fv,_⟩ := ed_evaluation_l Z hw emb t₀ t₁ d₂ ad sf₁
  obtain_dep ⟨f₂,fk,sy⟩ := fv
  obtain_dep ⟨z,_,yz⟩ := el₁.1.1.2.2 y₁ hy₁
  obtain_dep ⟨f',_,f'f⟩ := el₁.1.1.2.2 f₂ (ek.1.1.output_mem_of_pairMember fk)
  have eq := el₀.1.1.1.2 f₁ f' f (move f₁ f₂ f' fk f'f) ff₁
  have az : Rd_entry_d a z f := eq ▸ (el₁.entry_l Z hw t₁ tw m₁ target.terminal sa yz f'f).mp sy
  have zy := (fn0_function_l kp ff).1.2 a z y az ay
  obtain_dep ⟨x₂,hx₂,xx₂⟩ := ek.1.1.2.2 x₁ (eπ.1.1.output_mem_of_pairMember xx₀)
  obtain_dep ⟨w,_,xw⟩ := el₁.1.1.2.2 x₂ hx₂
  have wx := el₀.1.1.1.2 x₁ w x (move x₁ x₂ w xx₂ xw) xx₁
  have yx₁ := (el₁.member_l I Z hw m₁ target.terminal (zy ▸ yz) (wx ▸ xw)).mpr yx
  obtain_dep ⟨h,eh,hs⟩ := smap_comp_l I Z eπ ek
  have dH := (hs D' D₂).mpr ⟨k₁.property,D,dD,d₂⟩
  have fH := (hs f₀ f₂).mpr ⟨sf₀.1,f₁,ff₀,fk⟩
  have xH := (hs x₀ x₂).mpr ⟨eπ.1.1.input_mem_of_pairMember xx₀,x₁,xx₀,xx₂⟩
  have tr₀ := nm_tail_trace_pull_l Z hw tX t₀ mX m₀ eπ dD uU' tr hs
  obtain_dep ⟨B,bU,bf⟩ := nm_seed_member_set_l Z hw tX t₁ mX m₁ eh thX dH ad tr₀ fH xH sy yx₁
  obtain_dep ⟨v,E,hv,hE,ve⟩ := nm_fibers_use_l Z tX mX propₛ sf₀ xV₀ bU bf
  obtain_dep ⟨v',hv',vv'⟩ := eπ.1.1.2.2 v (tX x₀ (eπ.1.1.input_mem_of_pairMember xx₀) v hv)
  obtain_dep ⟨v'',_,vv''⟩ := ek.1.1.2.2 v' hv'
  have vH := (hs v v'').mpr ⟨eπ.1.1.input_mem_of_pairMember vv',v',vv',vv''⟩
  have av'' := nm_seed_fiber_value_l Z hw tX t₁ mX m₁ eh tr₀ fH vH hE ve
  have sf₂ := (nm_tail_sfun_l Z hw t₀ t₁ m₀ m₁ ek d₂ fk).mp sf₁
  have eq := (fn0_function_l kp (sf₂.function_l t₁)).1.2 s v'' y₁ av'' sy
  exact (pr y).mpr ⟨v,v',vv',move v' y₁ y (eq ▸ vv'') (zy ▸ yz)⟩

private set_predicate Nm_tail_low_d / nm_tail_low_m (F H₀ V₀ i) in M :=
  ⟪∀ P, esp_entry(i,P,F) → ∀ x ∈ H₀, x ∈ V₀ → ∀ y ∈ P, y ∈ x → y ∈ H₀⟫

/-- 沿已构造的源迭代表，原低秩对象的全部前驱保持在原返回像内。 -/
theorem nm_tail_predecessors_l
    {ω κ ℓ U c Y R L B p G V g W T A d J β F H₀ K U₀ V₀ : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ℓ) (oκ : M.IsOrdinal κ)
    (src : Smem_d I c Y R) (ty : M.TransitiveSet Y) (target : Nm_tail_frame_d Z ω κ ℓ U c Y L B p G V g W T A d J)
    {Dₛ Uₛ Vₛ : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (dκ : Dₛ.val = κ) (uU : Uₛ.val = U) (vf : Rd_entry_d Vₛ.val V₀ J)
    (small : Nm_small_fibers_d Dₛ Uₛ Vₛ) (th : Sc_theory_d I ω Y R)
    (kJ : Rd_entry_d κ K J) (uJ : Rd_entry_d U U₀ J) (vH : M.mem V₀ H₀)
    (succ : M.SuccessorOf β ℓ) (seq : M.IsSequenceOfLength I F β)
    (base : ∀ o H, (∀ x, ¬ M.mem x o) → Rd_entry_d o H F → H = H₀)
    (next : ∀ i j a P H, M.SuccessorOf j i → Rd_entry_d i a A → Rd_entry_d i P F → Rd_entry_d j H F →
      Nm_tail_eval_d W K a P H)
    (atLimit : ∀ α H, M.IsLimitOrdinal α → Rd_entry_d α H F →
      ∀ y, M.mem y H ↔ ∃ i P, M.mem i α ∧ Rd_entry_d i P F ∧ M.mem y P)
    (good : ∀ a P, Rd_entry_d a P F → Nm_tail_valid_d I ω ℓ d W p g F K U₀ a P) :
    ∀ i P, Rd_entry_d i P F → ∀ x, M.mem x H₀ → M.mem x V₀ → ∀ y, M.mem y P → M.mem y x → M.mem y H₀ := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨o,empty,ho,_⟩ := target.zero
  obtain ⟨P₀,oP⟩ := (seq.2.2 o).mp (seq.1.transitive ℓ succ.predecessor_mem o ho)
  have e₀ := base o P₀ empty oP
  have start i P (iP : Rd_entry_d i P F) : M.MemberSubset H₀ P := by
    by_cases ne : ∃ x, M.mem x i
    · have oi := (seq.1.mem ((seq.2.2 i).mpr ⟨P,iP⟩)).empty_mem_of_nonempty kp ne empty
      exact e₀ ▸ (good i P iP).2.2.2.2 o oi P₀ oP
    · have ei := base i P (fun z hz => ne ⟨z,hz⟩) iP
      exact ei ▸ fun _ h => h
  let Q i := Nm_tail_low_d F H₀ V₀ i
  let ρ : Env M 3 := ⟨fun i => [F,H₀,V₀].get i, fun _ => F⟩
  let φ : UnarySchema 3 := {code := closedₛ nm_tail_low_m (.bound 1) (.bound 2) (.bound 3) .newest}
  have sat i : φ.denote ρ i ↔ Q i := readₛ nm_tail_low_sat_l Z.1 ..
  have all b (hb : M.mem b β) : Q b := by
    suffices M.mem b β → Q b from this hb
    apply Structure.IsOrdinal.induction (seq.1.mem hb) (fun i => M.mem i β → Q i)
    · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d Z φ.neg ρ b
      exact ⟨C,fun i => (sep i).trans (and_congr_right fun hi =>
        (UnarySchema.denote_neg φ ρ i).trans ((not_congr (sat i)).trans
          ⟨fun hn h => hn (h (seq.1.transitive b hb i hi)),fun hn h => hn (fun _ => h)⟩))⟩
    · intro j oj ih jb P jP x xH xV y yP yx
      have ih i hi := ih i hi (seq.1.transitive j jb i hi)
      rcases js_ordinal_cases_l Z.1 oj with e | ⟨i,hi,hs⟩ | la
      · exact base j P e jP ▸ yP
      · have jℓ : M.mem j ℓ := ((succ j).mp jb).elim id (fun e =>
          (it_successor_not_limit_l Z.1 (oj.mem hi) ((Z.1.eq_of_same_members j ℓ e) ▸ hs) lim).elim)
        have iℓ := lim.1.transitive j jℓ i hi
        obtain_dep ⟨Q,iQ⟩ := (seq.2.2 i).mp (seq.1.transitive j jb i hi)
        obtain_dep ⟨a,_,av⟩ := target.seeds.2.2 i iℓ
        have h := good i Q iQ
        have inside z (hz : M.mem z Q) := h.2.2.2.1.elim (fun e => (KP.mem_irrefl_d kp ℓ (e ▸ iℓ)).elim) (fun m => m z hz)
        have h₀ := start i Q iQ
        have yp := nm_tail_low_step_l Z hw lim oκ src ty target dκ uU vf small th kJ uJ av iℓ jℓ hs
          h.1 inside h.2.1 h.2.2.1 (h₀ V₀ vH) (next i j a Q P hs av iQ jP) (h₀ x xH) xV yP yx
        exact ih i hi Q iQ x xH xV y yp yx
      · obtain_dep ⟨i,Q,hi,iQ,yQ⟩ := (atLimit j P la jP y).mp yP
        exact ih i hi Q iQ x xH xV y yQ yx
  exact fun i P iP => all i ((seq.2.2 i).mpr ⟨P,iP⟩) P iP

/-- 前驱像已经闭合时，两个返回图之间的实际尾映射逐点固定原低秩段。 -/
theorem nm_tail_fixed_l {ω c X R b Y S d W T N H₀ H V₀ root r i : M.Domain}
    (hw : M.IsOmega ω) (mX : Smem_d I c X R) (mY : Smem_d I b Y S) (mW : Smem_d I d W T)
    (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y) (tN : M.TransitiveSet N) (nX : M.mem N X)
    (e₀ : Smap_d I ω c d X W root) (e : Smap_d I ω b d Y W r) (ei : Smap_d I ω c b X Y i)
    (h₀ : M.IsRangeOf I H₀ root) (h : M.IsRangeOf I H r) (nV : Rd_entry_d N V₀ root)
    (comm : ∀ x y z, Rd_entry_d x y i → Rd_entry_d y z r → Rd_entry_d x z root)
    (keep : ∀ x, M.mem x H₀ → M.mem x V₀ → ∀ y, M.mem y H → M.mem y x → M.mem y H₀) :
    ∀ x, M.mem x N → Rd_entry_d x x i := by
  let φ : UnarySchema 2 := {code := closedₛ (.imp (.mem .newest (.bound 1)) (rd_entry0_m .newest .newest (.bound 2)))}
  let ρ : Env M 2 := ⟨Fin.cases N (fun _ => i),fun _ => N⟩
  have sat x : φ.denote ρ x ↔ (M.mem x N → Rd_entry_d x x i) := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  have all x := ZF.mem_ind_l M Z I φ ρ (by
    intro x ih
    apply (sat x).mpr
    intro hx
    obtain_dep ⟨u,hu,xu⟩ := ei.1.1.2.2 x (tX N nX x hx)
    obtain_dep ⟨z,_,uz⟩ := e.1.1.2.2 u hu
    have xz := comm x u z xu uz
    have zH := (h₀ z).mpr ⟨x,xz⟩
    have zV := (e₀.member_l I Z hw mX mW xz nV).mp hx
    have fx y (hy : M.mem y x) : Rd_entry_d y y i := (sat y).mp (ih y hy) (tN x hx y hy)
    have eq := Z.1.eq_of_same_members u x (fun w => ⟨fun wu => by
      obtain_dep ⟨v,_,wv⟩ := e.1.1.2.2 w (tY u hu w wu)
      have vz := (e.member_l I Z hw mY mW wv uz).mp wu
      obtain_dep ⟨y,yv⟩ := (h₀ v).mp (keep z zH zV v ((h v).mpr ⟨w,wv⟩) vz)
      have yx := (e₀.member_l I Z hw mX mW yv xz).mpr vz
      obtain_dep ⟨w',_,yw'⟩ := ei.1.1.2.2 y (tX x (tX N nX x hx) y yx)
      obtain_dep ⟨v',_,w'v'⟩ := e.1.1.2.2 w' (ei.1.1.output_mem_of_pairMember yw')
      have ev := e₀.1.1.1.2 y v' v (comm y w' v' yw' w'v') yv
      have yw := e.1.2 w' w v (ev ▸ w'v') wv ▸ yw'
      exact ei.1.1.1.2 y y w (fx y yx) yw ▸ yx,
      fun wx => (ei.member_l I Z hw mX mY (fx w wx) xu).mp wx⟩)
    exact eq ▸ xu) x
  exact fun x => (sat x).mp (all x)

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasuredTailStable
