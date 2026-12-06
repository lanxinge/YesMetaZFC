import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailFibers

/-! # 正规尾迭代保留原低秩对象的全部前驱 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨c₀,Y₀,R₀,c₁,Y₁,R₁,k,l₀,l₁,D,U₁,s,m₀,t₀,m₁,t₁,ek,el₀,el₁,ord,dK,uK,sa,normal,move,range,_,J₀,eJ,dd,uu,leg⟩ :=
    nm_target_edge_l Z hw lim.1 oκ (dκ ▸ Dₛ.property) src ty target hi hj js kJ uJ av
  obtain ⟨b,X,Rₛ,r,mX,tX,er,rr⟩ := old
  obtain ⟨π,eπ,_,pr⟩ := nm_range_factor_l Z er el₀ rr (fun z hz => (range z).mpr (inside z hz))
  have pull z w (zw : Rd_entry_d z w l₀) (hw : M.mem w P) : ∃ v, Rd_entry_d v z π := by
    obtain ⟨v,z',vz',z'w⟩ := (pr w).mp hw
    exact ⟨v,el₀.1.2 z' z w z'w zw ▸ vz'⟩
  obtain ⟨V₁,_,vv⟩ := eJ.1.1.2.2 Vₛ.val Vₛ.property
  have vV := leg Vₛ.val V₁ V₀ vv vf
  obtain ⟨D',dD⟩ := pull D K dK kP
  obtain ⟨u,uU'⟩ := pull U₁ U₀ uK uP
  obtain ⟨V',vV'⟩ := pull V₁ V₀ vV vP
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
  obtain ⟨_,f,fP,⟨C,cW,ff⟩,ay⟩ := (ev y).mp yQ
  obtain ⟨f₀,f₁,ff₀,ff₁⟩ := (pr f).mp fP
  have sfW : Sfun_d W K f := ⟨el₀.1.1.output_mem_of_pairMember ff₁,C,cW,ff⟩
  have sf₁ := (nm_tail_sfun_l Z hw t₀ tw m₀ target.terminal el₀ dK ff₁).mpr sfW
  have sf₀ := (nm_tail_sfun_l Z hw tX t₀ mX m₀ eπ dD ff₀).mpr sf₁
  obtain ⟨x₀,x₁,xx₀,xx₁⟩ := (pr x).mp xP
  have xV₀ := (eπ.member_l I Z hw mX m₀ xx₀ vV').mpr
    ((el₀.member_l I Z hw m₀ target.terminal xx₁ vV).mpr xV)
  obtain ⟨tr,D₂,d₂,ad,_⟩ := normal
  obtain ⟨o,empty⟩ := KP.exists_empty kp
  have emb : Spred_emb_d I ω Y₀ o Y₁ o k := ⟨c₀,R₀,c₁,R₁,m₀.empty_pred_l I empty,m₁.empty_pred_l I empty,ek⟩
  obtain ⟨y₁,hy₁,fv,_⟩ := ed_evaluation_l Z hw emb t₀ t₁ d₂ ad sf₁
  obtain ⟨f₂,fk,sy⟩ := fv
  obtain ⟨z,_,yz⟩ := el₁.1.1.2.2 y₁ hy₁
  obtain ⟨f',_,f'f⟩ := el₁.1.1.2.2 f₂ (ek.1.1.output_mem_of_pairMember fk)
  have eq := el₀.1.1.1.2 f₁ f' f (move f₁ f₂ f' fk f'f) ff₁
  have az : Rd_entry_d a z f := eq ▸ (el₁.entry_l Z hw t₁ tw m₁ target.terminal sa yz f'f).mp sy
  have zy := (fn0_function_l kp ff).1.2 a z y az ay
  obtain ⟨x₂,hx₂,xx₂⟩ := ek.1.1.2.2 x₁ (eπ.1.1.output_mem_of_pairMember xx₀)
  obtain ⟨w,_,xw⟩ := el₁.1.1.2.2 x₂ hx₂
  have wx := el₀.1.1.1.2 x₁ w x (move x₁ x₂ w xx₂ xw) xx₁
  have yx₁ := (el₁.member_l I Z hw m₁ target.terminal (zy ▸ yz) (wx ▸ xw)).mpr yx
  obtain ⟨h,eh,hs⟩ := smap_comp_l I Z eπ ek
  have dH := (hs D' D₂).mpr ⟨k₁.property,D,dD,d₂⟩
  have fH := (hs f₀ f₂).mpr ⟨sf₀.1,f₁,ff₀,fk⟩
  have xH := (hs x₀ x₂).mpr ⟨eπ.1.1.input_mem_of_pairMember xx₀,x₁,xx₀,xx₂⟩
  have tr₀ := nm_tail_trace_pull_l Z hw tX t₀ mX m₀ eπ dD uU' tr hs
  obtain ⟨B,bU,bf⟩ := nm_seed_member_set_l Z hw tX t₁ mX m₁ eh thX dH ad tr₀ fH xH sy yx₁
  obtain ⟨v,E,hv,hE,ve⟩ := nm_fibers_use_l Z tX mX propₛ sf₀ xV₀ bU bf
  obtain ⟨v',hv',vv'⟩ := eπ.1.1.2.2 v (tX x₀ (eπ.1.1.input_mem_of_pairMember xx₀) v hv)
  obtain ⟨v'',_,vv''⟩ := ek.1.1.2.2 v' hv'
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
  obtain ⟨o,empty,ho,_⟩ := target.zero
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
    · obtain ⟨C,sep⟩ := ZF.separation_exists_d Z φ.neg ρ b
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
        obtain ⟨Q,iQ⟩ := (seq.2.2 i).mp (seq.1.transitive j jb i hi)
        obtain ⟨a,_,av⟩ := target.seeds.2.2 i iℓ
        have h := good i Q iQ
        have inside z (hz : M.mem z Q) := h.2.2.2.1.elim (fun e => (KP.mem_irrefl_d kp ℓ (e ▸ iℓ)).elim) (fun m => m z hz)
        have h₀ := start i Q iQ
        have yp := nm_tail_low_step_l Z hw lim oκ src ty target dκ uU vf small th kJ uJ av iℓ jℓ hs
          h.1 inside h.2.1 h.2.2.1 (h₀ V₀ vH) (next i j a Q P hs av iQ jP) (h₀ x xH) xV yP yx
        exact ih i hi Q iQ x xH xV y yp yx
      · obtain ⟨i,Q,hi,iQ,yQ⟩ := (atLimit j P la jP y).mp yP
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
    obtain ⟨u,hu,xu⟩ := ei.1.1.2.2 x (tX N nX x hx)
    obtain ⟨z,_,uz⟩ := e.1.1.2.2 u hu
    have xz := comm x u z xu uz
    have zH := (h₀ z).mpr ⟨x,xz⟩
    have zV := (e₀.member_l I Z hw mX mW xz nV).mp hx
    have fx y (hy : M.mem y x) : Rd_entry_d y y i := (sat y).mp (ih y hy) (tN x hx y hy)
    have eq := Z.1.eq_of_same_members u x (fun w => ⟨fun wu => by
      obtain ⟨v,_,wv⟩ := e.1.1.2.2 w (tY u hu w wu)
      have vz := (e.member_l I Z hw mY mW wv uz).mp wu
      obtain ⟨y,yv⟩ := (h₀ v).mp (keep z zH zV v ((h v).mpr ⟨w,wv⟩) vz)
      have yx := (e₀.member_l I Z hw mX mW yv xz).mpr vz
      obtain ⟨w',_,yw'⟩ := ei.1.1.2.2 y (tX x (tX N nX x hx) y yx)
      obtain ⟨v',_,w'v'⟩ := e.1.1.2.2 w' (ei.1.1.output_mem_of_pairMember yw')
      have ev := e₀.1.1.1.2 y v' v (comm y w' v' yw' w'v') yv
      have yw := e.1.2 w' w v (ev ▸ w'v') wv ▸ yw'
      exact ei.1.1.1.2 y y w (fx y yx) yw ▸ yx,
      fun wx => (ei.member_l I Z hw mX mY (fx w wx) xu).mp wx⟩)
    exact eq ▸ xu) x
  exact fun x => (sat x).mp (all x)

end YesMetaZFC.SetTheory.LargeCardinal
