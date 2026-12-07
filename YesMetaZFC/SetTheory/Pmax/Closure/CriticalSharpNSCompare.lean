import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNSWindow

/-! # 在同一个原 NS 商中比较短项的序数值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
section Cut
variable {M N : Structure.{u}}

/-- 两个传递截口如果逐点实现同一外部良基成员关系，就在原始目标中相等。 -/
theorem cl_cut_eq_l (ext : Extensional N) (wf : WellFounded M.mem) {γ : M.Domain}
    {a b : N.Domain} (ta : N.TransitiveSet a) (tb : N.TransitiveSet b)
    {F G : M.Domain → N.Domain → Prop}
    (fa : ∀ q, N.mem q a ↔ ∃ x, M.mem x γ ∧ F x q)
    (gb : ∀ q, N.mem q b ↔ ∃ x, M.mem x γ ∧ G x q)
    (ft : ∀ x, M.mem x γ → ∃ q, F x q) (gt : ∀ x, M.mem x γ → ∃ q, G x q)
    (fm : ∀ x y q r, F x q → F y r → (N.mem q r ↔ M.mem x y))
    (gm : ∀ x y q r, G x q → G y r → (N.mem q r ↔ M.mem x y)) : a = b := by
  have eq (x : M.Domain) : ∀ q r, M.mem x γ → F x q → G x r → q = r := by
    induction x using wf.induction with
    | h x ih =>
      intro q r hx xq xr
      have qa := (fa q).mpr ⟨x,hx,xq⟩
      have rb := (gb r).mpr ⟨x,hx,xr⟩
      apply ext.eq_of_same_members q r
      intro p
      constructor
      · intro pq
        obtain_dep ⟨y,hy,yp⟩ := (fa p).mp (ta q qa p pq)
        have yx := (fm y x p q yp xq).mp pq
        obtain_dep ⟨s,ys⟩ := gt y hy
        exact (ih y yx p s hy yp ys).symm ▸ (gm y x s r ys xr).mpr yx
      · intro pr
        obtain_dep ⟨y,hy,yp⟩ := (gb p).mp (tb r rb p pr)
        have yx := (gm y x p r yp xr).mp pr
        obtain_dep ⟨s,ys⟩ := ft y hy
        exact (ih y yx s p hy ys yp) ▸ (fm y x s q ys xq).mpr yx
  apply ext.eq_of_same_members a b
  intro q
  constructor
  · intro hq
    obtain_dep ⟨x,hx,xq⟩ := (fa q).mp hq
    obtain_dep ⟨r,xr⟩ := gt x hx
    exact (gb q).mpr ⟨x,hx,(eq x q r hx xq xr).symm ▸ xr⟩
  · intro hq
    obtain_dep ⟨x,hx,xq⟩ := (gb q).mp hq
    obtain_dep ⟨r,xr⟩ := ft x hx
    exact (fa q).mpr ⟨x,hx,(eq x r q hx xr xq) ▸ xr⟩

end Cut

variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

section Constant
variable {Ω : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U)
local_alias "N" => nu_pred_structure_l I hU Z
local_alias "NZ" => ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)
local_alias "NK" => ZF.modelsKP (ZFC.models_zf_l (nu_pred_models_zfc_l hU CM))
local_alias "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)))
local_alias "im" => Nu_pred_image_d I hU

/-- 同一个内部函数的常值像保留每一个标准有限坐标。 -/
private theorem cl_ns_seq_const_l {m : Nat} {n V t : M.Domain} {n' V' t' : (N).Domain}
    {p : Fin m → M.Domain} {p' : Fin m → (N).Domain}
    (nn : Num_d m n) (seq : Wt_seq_d I p t) (pV : ∀ i, M.mem (p i) V)
    (in₀ : im n n') (iV : im V V') (it : im t t') (ip : ∀ i, im (p i) (p' i)) : Wt_seq_d J p' t' := by
  let ρ : Env M 3 := ⟨Fin.cases n (Fin.cases V fun _ => t),fun _ => n⟩
  let τ : Env N 3 := ⟨Fin.cases n' (Fin.cases V' fun _ => t'),fun _ => n'⟩
  let φ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
  have ff := (fn0_sat_l (NZ).1 τ ..).mp ((nu_pred_elementary_l hU CM φ (fn0_m_freeClosed _ _ _ rfl rfl rfl) ρ τ
    (Fin.cases in₀ (Fin.cases iV fun _ => it))).mpr ((fn0_sat_l Z.1 ρ ..).mpr
      (fn0_of_function_l K (seq.function_l I K nn pV))))
  have nf := (cl_ns_num_l CM hU in₀).mpr nn
  refine ⟨(fn0_function_l NK ff).1.1,fun k y => ?_⟩
  have row (i : Fin m) (nk : Num_d i.val k) : Rd_entry_d k (p' i) t' := by
    obtain_dep ⟨j,jj⟩ := num_exists_l K i.val
    obtain_dep ⟨q,jq⟩ := nu_pred_image_total_l I hU Z j
    have eq := num_unique_l (NZ).1 ((cl_ns_num_l CM hU jq).mpr jj) nk
    exact eq ▸ (nu_pred_entry_l hU CM jq (ip i) it).mpr ((seq.entries j (p i)).mpr ⟨i,jj,rfl⟩)
  refine ⟨?_,fun ⟨i,hi,eq⟩ => eq ▸ row i hi⟩
  intro ky
  obtain_dep ⟨i,hi⟩ := (wt_num_members_l (NZ).1 nf k).mp (ff.bound_l ky).1
  exact ⟨i,hi,(fn0_function_l NK ff).1.2 k _ _ (row i hi) ky⟩

private theorem cl_ns_wsk_const_l {ω c X B a i t x : M.Domain} {w d Y A a' i' t' x' : (N).Domain}
    (iw : im ω w) (id : im c d) (iY : im X Y) (iA : im B A) (ia : im a a') (ii : im i i')
    (it : im t t') (ix : im x x') : Wsk_value_d J w d Y A a' i' t' x' ↔ Wsk_value_d I ω c X B a i t x := by
  let ρ : Env M 8 := ⟨Fin.cases ω (Fin.cases c (Fin.cases X (Fin.cases B
    (Fin.cases a (Fin.cases i (Fin.cases t fun _ => x)))))),fun _ => ω⟩
  let τ : Env N 8 := ⟨Fin.cases w (Fin.cases d (Fin.cases Y (Fin.cases A
    (Fin.cases a' (Fin.cases i' (Fin.cases t' fun _ => x')))))),fun _ => w⟩
  let φ := wsk_value_m (𝒞 := kpair_convention_l) (.bound (0 : Fin 8)) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  exact (wsk_value_sat_l J (NZ).1 τ ..).symm.trans ((nu_pred_elementary_l hU CM φ
    (wsk_value_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) ρ τ
    (Fin.cases iw (Fin.cases id (Fin.cases iY (Fin.cases iA (Fin.cases ia (Fin.cases ii (Fin.cases it fun _ => ix)))))))).trans
    (wsk_value_sat_l I Z.1 ρ ..))

private theorem cl_ns_formula_const_l {ω a l F k : M.Domain} {w q : (N).Domain}
    (iw : im ω w) (aq : im a q) (form : Sformula_d I ω a l F k) :
    ∃ l' F' k', Sformula_d J w q l' F' k' := by
  obtain_dep ⟨l',il⟩ := nu_pred_image_total_l I hU Z l
  obtain_dep ⟨F',iF⟩ := nu_pred_image_total_l I hU Z F
  obtain_dep ⟨k',ik⟩ := nu_pred_image_total_l I hU Z k
  let ρ : Env M 5 := ⟨Fin.cases ω (Fin.cases a (Fin.cases l (Fin.cases F fun _ => k))),fun _ => ω⟩
  let τ : Env N 5 := ⟨Fin.cases w (Fin.cases q (Fin.cases l' (Fin.cases F' fun _ => k'))),fun _ => w⟩
  let φ := sformula_m (𝒞 := kpair_convention_l) (.bound (0 : Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have move := nu_pred_elementary_l hU CM φ
    (sformula_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ τ
    (Fin.cases iw (Fin.cases aq (Fin.cases il (Fin.cases iF fun _ => ik))))
  exact ⟨l',F',k',(sformula_sat_l J (NZ).1 τ ..).mp (move.mpr ((sformula_sat_l I Z.1 ρ ..).mpr form))⟩

/-- 同一内部源内的两个递增赋值给出相同的项成员关系。
    两张真实序数图把该比较送到 γ 和后继代表的全部前驱。 -/
theorem cl_ns_em_cut_l {ω B κ j θ ℓ γ : M.Domain} {s f : Nu_rep_m I Ω}
    (std : Omega_std_d ω) (ℓκ : M.mem ℓ κ)
    (chart : Cl_ns_em_pair_d CM hU ω B κ j θ ℓ γ s f) :
    ∃ L : M.Domain → (N).Domain → Prop,
      (∀ x, M.mem x γ → ∃ q, L x q) ∧
      (∀ q, (N).mem q (nu_pred_class_l I hU f) ↔ ∃ x, M.mem x γ ∧ L x q) ∧
      ∀ x y q r, L x q → L y r → ((N).mem q r ↔ M.mem x y) := by
  classical
  obtain_dep ⟨X,c,R,e,H,V,b,P,h,src,θb,Vread,Pread,hb,hm,raw⟩ := chart
  obtain_dep ⟨_,_,hBX,BX,HX,cap,en,inc,_⟩ := src
  obtain_dep ⟨w,d,Y,A,k,e',_,H',R',iw,id,iY,iA,_,_,_,iH,nw,source,bases,nat,std',codes,
    θ',β,V',p,P',g,_,_,θβ,βk,bl,_,_,θp,Vread',Pread',gb,gm,
    F,_,Fto,Ffrom,Fmem,_,Fθ,_,_,_⟩ := raw
  obtain_dep ⟨src',tr',hAY,AY,HY,cap',en',inc',ind'⟩ := source
  let kP := ZF.modelsKP (NZ)
  have oκ := inc.1.1.1
  have ok := inc'.1.1.1
  have oℓ := oκ.mem ℓκ
  have leftLabel {i j : M.Domain} {q : (N).Domain} (iq : F i q) (jq : F j q) : i = j := by
    have ii := (Fto i).mpr ⟨q,iq⟩
    have jj := (Fto j).mpr ⟨q,jq⟩
    rcases oℓ.wellOrder.linear.compare i ii j jj with h | h | h
    · exact Z.1.eq_of_same_members i j h
    · exact (KP.mem_irrefl_d kP q ((Fmem i j q q iq jq).mpr h)).elim
    · exact (KP.mem_irrefl_d kP q ((Fmem j i q q jq iq).mpr h)).elim
  let A₀ := {a : (N).Domain // (N).mem a A}
  let B₀ := {q : (N).Domain // (N).mem q β}
  let G := A₀ ⊕ B₀
  obtain_dep ⟨u,hu⟩ := Classical.axiomOfChoice (fun a : A₀ => (bases a.val).mp a.property)
  obtain ⟨j₀,hj₀⟩ := Classical.axiomOfChoice (fun a : B₀ => (Ffrom a.val).mp a.property)
  have jℓ a := (Fto (j₀ a)).mpr ⟨a.val,hj₀ a⟩
  obtain_dep ⟨r,hr⟩ := Classical.axiomOfChoice (fun a : B₀ => en.1.1.2.2 (j₀ a) (oκ.transitive ℓ ℓκ _ (jℓ a)))
  obtain_dep ⟨v,hv⟩ := Classical.axiomOfChoice (fun a : B₀ => nu_pred_image_total_l I hU Z (r a))
  obtain_dep ⟨r',hr'⟩ := Classical.axiomOfChoice (fun a : B₀ => en'.1.1.2.2 a.val (ok.transitive β βk _ a.property))
  let π : G → M.Domain := Sum.elim u r
  let ρ : G → (N).Domain := Sum.elim Subtype.val v
  let τ : G → (N).Domain := Sum.elim Subtype.val r'
  have old (a : G) : im (π a) (ρ a) := by
    cases a with
    | inl x => exact (hu x).2
    | inr x => exact hv x
  have πV (a : G) : M.mem (π a) V := by
    cases a with
    | inl x => exact (Vread _).mpr (Or.inl (hu x).1)
    | inr x => exact (Vread _).mpr (Or.inr ⟨j₀ x,jℓ x,(hr x).2⟩)
  have τV (a : G) : (N).mem (τ a) V' := by
    cases a with
    | inl x => exact (Vread' _).mpr (Or.inl x.property)
    | inr x => exact (Vread' _).mpr (Or.inr ⟨x.val,x.property,(hr' x).2⟩)
  have ρY (a : G) : (N).mem (ρ a) Y := by
    cases a with
    | inl x => exact AY x.val x.property
    | inr x => exact (nu_pred_image_member_l I hU (hv x) iY).mpr (HX _ (hr x).1)
  have τY (a : G) : (N).mem (τ a) Y := by
    cases a with
    | inl x => exact AY x.val x.property
    | inr x => exact HY _ (hr' x).1
  have πX (a : G) : M.mem (π a) X := (nu_pred_image_member_l I hU (old a) iY).mp (ρY a)
  have onto₀ x (hx : M.mem x V) : ∃ a : G, π a = x := by
    rcases (Vread x).mp hx with h | ⟨i,hi,ix⟩
    · obtain_dep ⟨q,xq⟩ := nu_pred_image_total_l I hU Z x
      let a : A₀ := ⟨q,(bases q).mpr ⟨x,h,xq⟩⟩
      exact ⟨.inl a,(nu_pred_image_eq_l I hU (hu a).2 xq).mp rfl⟩
    · obtain_dep ⟨q,iq⟩ := (Fto i).mp hi
      let a : B₀ := ⟨q,(Ffrom q).mpr ⟨i,iq⟩⟩
      have eq := leftLabel (hj₀ a) iq
      exact ⟨.inr a,en.1.1.1.2 i _ _ (eq ▸ (hr a).2) ix⟩
  have onto₁ q (hq : (N).mem q V') : ∃ a : G, τ a = q := by
    rcases (Vread' q).mp hq with h | ⟨i,hi,iq⟩
    · exact ⟨.inl ⟨q,h⟩,rfl⟩
    · let a : B₀ := ⟨i,hi⟩
      exact ⟨.inr a,en'.1.1.1.2 i _ _ (hr' a).2 iq⟩
  obtain_dep ⟨C,S,T,D,K₀,weak⟩ := wsk_exists_l J (NZ) nw d hAY
  obtain_dep ⟨Cf,Qf,Sf,Pf,Tf,Jf,Af,Ff,family⟩ := mc_family_exists_l (NZ) nw k d Y A A
  obtain ⟨D₀,bp⟩ := bp_exists_l J (NZ) w d Y A A H' Jf
  let Γ := Bp_term_m J w A β T
  let E (x : M.Domain) (y : (N).Domain) := ∃ (t : Γ) (q : (N).Domain), im x q ∧ (N).mem q Y ∧ (N).mem y Y ∧
    Wt_eval_d J K₀ ρ (St_realize_m J t) q ∧ Wt_eval_d J K₀ τ (St_realize_m J t) y
  have order₀ (a b : B₀) (ab : (N).mem a.val b.val) : (N).mem (v a) (v b) :=
    (nu_pred_image_member_l I hU (hv a) (hv b)).mpr (inc.2 _
      (en.1.1.input_mem_of_pairMember (hr a).2) _ (en.1.1.input_mem_of_pairMember (hr b).2)
      ((Fmem _ _ _ _ (hj₀ a) (hj₀ b)).mp ab) _ _ (hr a).2 (hr b).2)
  have order₁ (a b : B₀) (ab : (N).mem a.val b.val) : (N).mem (r' a) (r' b) :=
    inc'.2 _ (en'.1.1.input_mem_of_pairMember (hr' a).2) _
      (en'.1.1.input_mem_of_pairMember (hr' b).2) ab _ _ (hr' a).2 (hr' b).2
  have ρH a : (N).mem (v a) H' := (nu_pred_image_member_l I hU (hv a) iH).mpr (hr a).1
  have atom {x y : M.Domain} {q r : (N).Domain} (xq : E x q) (yr : E y r) : (N).mem q r ↔ M.mem x y := by
    obtain_dep ⟨t,u,xu,uY,qY,tu,tq⟩ := xq
    obtain_dep ⟨s,v,yv,vY,rY,sv,sr⟩ := yr
    have same := bl_assigned_l (NZ) nw ok bl.1 src' tr' weak AY HY cap' family bp ind' true t s
      ρ (fun _ => rfl) (fun a _ => ρH a) (fun a b _ _ => order₀ a b) tu sv
    have right := bl_assigned_l (NZ) nw ok bl.1 src' tr' weak AY HY cap' family bp ind' true t s
      τ (fun _ => rfl) (fun a _ => (hr' a).1) (fun a b _ _ => order₁ a b) tq sr
    have qr : Rd_entry_d q r R' ↔ (N).mem q r := (src'.2 q r).trans ((and_iff_right qY).trans (and_iff_right rY))
    have uv : Rd_entry_d u v R' ↔ M.mem x y := (src'.2 u v).trans ((and_iff_right uY).trans
      ((and_iff_right vY).trans (nu_pred_image_member_l I hU xu yv)))
    exact qr.symm.trans (right.symm.trans (same.trans uv))
  have paired {m : Nat} (t : Fin m → G) {a i n l L r : M.Domain}
      (ha : Sformula_d I ω a l L r) (hi : M.mem i ω) (hn : M.mem n ω) (nn : Num_d m n) :
      ∃ x y, E x y ∧ Et_seed_eval_d I ω c X B V x ∧ Et_seed_eval_d J w d Y A V' y ∧
        (∀ s x', Wt_seq_d I (π ∘ t) s → Wsk_value_d I ω c X B a i s x' → x' = x) ∧
        ∀ a' i' s y', im a a' → im i i' → Wt_seq_d J (τ ∘ t) s → Wsk_value_d J w d Y A a' i' s y' → y' = y := by
    obtain_dep ⟨a',ia⟩ := nu_pred_image_total_l I hU Z a
    obtain_dep ⟨i',ii⟩ := nu_pred_image_total_l I hU Z i
    obtain ⟨n',in₀⟩ := nu_pred_image_total_l I hU Z n
    have i'w := (nat i').mpr ⟨i,hi,ii⟩
    have n'w := (nat n').mpr ⟨n,hn,in₀⟩
    have nn' := (cl_ns_num_l CM hU in₀).mpr nn
    obtain_dep ⟨l',L',r',ha'⟩ := cl_ns_formula_const_l CM hU iw ia ha
    obtain_dep ⟨nr,nr'⟩ := std' r' (nw.transitive kP l' ha'.2.1.1 r' ha'.2.2)
    obtain_dep ⟨u,useq⟩ := wt_seq_exists_l I K (π ∘ t)
    obtain_dep ⟨u',iu⟩ := nu_pred_image_total_l I hU Z u
    have u'seq := cl_ns_seq_const_l CM hU nn useq (fun j => πX (t j)) in₀ iY iu (fun j => old (t j))
    obtain_dep ⟨v,vseq⟩ := wt_seq_exists_l J kP (τ ∘ t)
    obtain_dep ⟨x,xX,ux⟩ := wsk_value_total_l I (ω := ω) (c := c) (a := a) (i := i) (s := u) hBX
    obtain_dep ⟨q,xq⟩ := nu_pred_image_total_l I hU Z x
    have qY := (nu_pred_image_member_l I hU xq iY).mpr xX
    have uq := (cl_ns_wsk_const_l CM hU iw id iY iA ia ii iu xq).mpr ux
    obtain_dep ⟨y,yY,vy⟩ := wsk_value_total_l J (ω := w) (c := d) (a := a') (i := i') (s := v) hAY
    obtain_dep ⟨d₀,t₀,test⟩ := st_wsk_term_l (NZ) (G := G) nw src' tr' weak ha' i'w nn' nr'
    let app : Γ := .app t₀ (m+1) (Fin.lastCases (.app d₀ 0 Fin.elim0) (fun j => .gen (t j)))
    refine_pack ⟨x,y,⟨app,q,xq,qY,yY,test ρ t (fun j => ρY (t j)) qY u'seq uq,test τ t (fun j => τY (t j)) yY vseq vy⟩,
      ⟨a,i,n,u,l,L,r,ha,hi,hn,fn0_of_function_l K (useq.function_l I K nn (fun j => πV (t j))),ux⟩,
      ⟨a',i',n',v,l',L',r',ha',i'w,n'w,fn0_of_function_l kP (vseq.function_l J kP nn' (fun j => τV (t j))),vy⟩,?_,?_⟩
    · intro s x' seq sx
      have eq := Wt_seq_d.unique_l I Z.1 seq useq
      exact wsk_value_unique_l I (eq ▸ sx) ux
    · intro a₁ i₁ s y' ha₁ hi₁ seq sy
      have ae := (nu_pred_image_eq_l I hU ha₁ ia).mpr rfl
      have ie := (nu_pred_image_eq_l I hU hi₁ ii).mpr rfl
      have se := Wt_seq_d.unique_l J (NZ).1 seq vseq
      exact wsk_value_unique_l J (ae ▸ ie ▸ se ▸ sy) vy
  let aθ : B₀ := ⟨θ',θβ⟩
  have b₀ : π (.inr aθ) = b := en.1.1.1.2 θ _ _ (leftLabel (hj₀ aθ) Fθ ▸ (hr aθ).2) θb
  have p₀ : τ (.inr aθ) = p := en'.1.1.1.2 θ' _ _ (hr' aθ).2 θp
  have marker : E b p := ⟨.gen (.inr aθ),ρ (.inr aθ),b₀ ▸ old (.inr aθ),ρY (.inr aθ),p₀ ▸ τY (.inr aθ),rfl,p₀.symm⟩
  have forward x (hx : M.mem x P) : ∃ y, (N).mem y P' ∧ E x y := by
    obtain_dep ⟨xb,a,i,n,s,l,L,r,ha,hi,hn,fs,sx⟩ := (Pread x).mp hx
    obtain_dep ⟨m,nn⟩ := std n hn
    obtain_dep ⟨u,seq,uv⟩ := wt_seq_decode_l I K nn (fn0_function_l K fs)
    obtain_dep ⟨t,ht⟩ := wt_collect_l (fun i => onto₀ (u i) (uv i))
    have eq : π ∘ t = u := funext ht
    obtain_dep ⟨x',y,exy,_,ev,read,_⟩ := paired t ha hi hn nn
    have e := read s x (eq.symm ▸ seq) sx
    have val : E x y := e.symm ▸ exy
    exact ⟨y,(Pread' y).mpr ⟨(atom val marker).mpr xb,ev⟩,val⟩
  have backward y (hy : (N).mem y P') : ∃ x, M.mem x P ∧ E x y := by
    obtain_dep ⟨yp,a',i',n',s,l',L',r',ha',hi',hn',fs,sy⟩ := (Pread' y).mp hy
    obtain_dep ⟨a,l,L,r,ha,ia⟩ := codes a' l' L' r' ha'
    obtain_dep ⟨i,hi,ii⟩ := (nat i').mp hi'
    obtain_dep ⟨n,hn,in₀⟩ := (nat n').mp hn'
    obtain_dep ⟨m,nn⟩ := std n hn
    obtain_dep ⟨v,seq,vV⟩ := wt_seq_decode_l J kP ((cl_ns_num_l CM hU in₀).mpr nn) (fn0_function_l kP fs)
    obtain_dep ⟨t,ht⟩ := wt_collect_l (fun i => onto₁ (v i) (vV i))
    have eq : τ ∘ t = v := funext ht
    obtain_dep ⟨x,y',exy,ev,_,_,read⟩ := paired t ha hi hn nn
    have e := read a' i' s y ia ii (eq.symm ▸ seq) sy
    have val : E x y := e.symm ▸ exy
    exact ⟨x,(Pread x).mpr ⟨(atom val marker).mp yp,ev⟩,val⟩
  let L (a : M.Domain) (b : (N).Domain) := ∃ x y, E x y ∧ Rd_entry_d x a h ∧ Rd_entry_d y b g
  have total a (ha : M.mem a γ) : ∃ b, L a b := by
    obtain_dep ⟨x,hx,xa⟩ := hb.2 a ha
    obtain_dep ⟨y,hy,exy⟩ := forward x hx
    obtain_dep ⟨b,_,yb⟩ := gb.1.1.2.2 y hy
    exact_pack ⟨b,x,y,exy,xa,yb⟩
  refine ⟨L,total,?_,?_⟩
  · intro b
    refine ⟨?_,fun ⟨a,_,x,y,_,_,yb⟩ => gb.1.1.output_mem_of_pairMember yb⟩
    intro hb₀
    obtain_dep ⟨y,hy,yb⟩ := gb.2 b hb₀
    obtain_dep ⟨x,hx,exy⟩ := backward y hy
    obtain_dep ⟨a,ha,xa⟩ := hb.1.1.2.2 x hx
    exact_pack ⟨a,ha,x,y,exy,xa,yb⟩
  · rintro a b q r ⟨x,y,exy,xa,yq⟩ ⟨v,w,evw,vb,wr⟩
    exact (gm y w q r yq wr).symm.trans ((atom exy evw).trans (hm x v a b xa vb))

end Constant
end YesMetaZFC.SetTheory.Pmax
