import YesMetaZFC.SetTheory.Descriptive.Coding.Prefix
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax

/-! # 实数同长规约的有限前缀图 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

structure Pf_map_d (I : kpair_convention_l.Interpretation M) (ω F g : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I g F F
  length : ∀ s t n, Rd_entry_d s t g → M.mem n ω → Fn0_d n ω s → Fn0_d n ω t
  mono : ∀ s t u v, Rd_entry_d s t g → Rd_entry_d u v g → M.MemberSubset s u → M.MemberSubset t v

/-- 评价只读取地面有限前缀图中的实际条目。 -/
noncomputable def Pf_eval_d (g x y : M.Domain) : Prop :=
  ∀ s t, Rd_entry_d s t g → M.MemberSubset s x → M.MemberSubset t y

private set_predicate Pf_link_d / pf_link_m (ω B f s t) in M :=
  ⟪∃ n ∈ ω, Fn0_d(n,ω,s) ∧ Fn0_d(n,ω,t) ∧
    ∃ x ∈ B, ∃ y ∈ B, rd_entry0_sat_l(x,y,f) ∧ s ⊆ x ∧ t ⊆ y⟫

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 同长规约在所有内部有限词上给出实际函数图，并与前缀包含交换。 -/
theorem pf_map_exists_l {ω B F f : M.Domain} (hB : Baire_d I ω B) (hF : Fseq_space_d I ω ω F)
    (f₀ : M.IsSetFunctionFromTo I f B B)
    (lip : ∀ x x' y y' h, Rd_entry_d x y f → Rd_entry_d x' y' f → M.mem h ω →
      (∀ i, M.mem i h → ∀ v, Rd_entry_d i v x ↔ Rd_entry_d i v x') →
      ∀ i, M.mem i h → ∀ v, Rd_entry_d i v y ↔ Rd_entry_d i v y') :
    ∃ g, Pf_map_d I ω F g ∧ ∀ x y, Rd_entry_d x y f → Pf_eval_d g x y := by
  let kp := ZF.modelsKP z
  let hw := hB.1
  let ρ : Env M 3 := ⟨fun i => [ω,B,f].get i,fun _ => B⟩
  let φ : BinarySchema 3 := {code := closedₛ pf_link_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  have sat s t : φ.denote ρ s t ↔ Pf_link_d ω B f s t := readₛ pf_link_sat_l z.1 ..
  have result {n s t x y : M.Domain} (nw : M.mem n ω) (fs : Fn0_d n ω s) (ft : Fn0_d n ω t)
      (xy : Rd_entry_d x y f) (sx : M.MemberSubset s x) (ty : M.MemberSubset t y) :
      φ.denote ρ s t := (sat s t).mpr ⟨n,nw,fs,ft,x,f₀.input_mem_of_pairMember xy,
        y,f₀.output_mem_of_pairMember xy,xy,sx,ty⟩
  have transfer {n s t x y x' y' : M.Domain} (nw : M.mem n ω) (fs : Fn0_d n ω s) (ft : Fn0_d n ω t)
      (xy : Rd_entry_d x y f) (xy' : Rd_entry_d x' y' f) (sx : M.MemberSubset s x)
      (sx' : M.MemberSubset s x') (ty : M.MemberSubset t y) : M.MemberSubset t y' := by
    have cut {x : M.Domain} (sx : M.MemberSubset s x) (xx : M.mem x B) :=
      (ds_restrict_iff_l I (fn0_function_l kp fs) ((hB.2 x).mp xx).1).mpr sx
    have a := cut sx (f₀.input_mem_of_pairMember xy)
    have b := cut sx' (f₀.input_mem_of_pairMember xy')
    have eq := lip x x' y y' n xy xy' nw (fun i hi v =>
      ⟨fun h => ((b.2 i v).mp ((a.2 i v).mpr ⟨hi,h⟩)).2,
       fun h => ((a.2 i v).mp ((b.2 i v).mpr ⟨hi,h⟩)).2⟩)
    intro p hp
    obtain_dep ⟨i,in₀,v,_,iv⟩ := ft.1 p hp
    obtain_dep ⟨q,iq,hq⟩ := (eq i in₀ v).mp ⟨p,iv,ty p hp⟩
    exact kpair_unique_l M z.1 iq iv ▸ hq
  obtain_dep ⟨g,fg,graph⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := F) (target := F)
    (fun s hs => by
      obtain_dep ⟨n,nw,fs⟩ := (hF s).mp hs
      obtain_dep ⟨o,_,ow⟩ := hw.1.1
      obtain_dep ⟨x,fx,sx,_⟩ := ds_extend_l I z hw nw fs ow
      obtain_dep ⟨y,yB,xy⟩ := f₀.2.2 x ((hB.2 x).mpr fx)
      have fy := (hB.2 y).mp yB
      obtain_dep ⟨t,ft,ty,_⟩ := ds_prefix_l I z hw fy nw
      exact ⟨t,result nw (fn0_of_function_l kp fs) (fn0_of_function_l kp ft) xy
        ((ds_restrict_iff_l I fs fx.1).mp sx) ((ds_restrict_iff_l I ft fy.1).mp ty)⟩)
    (fun s _ t u ht hu => by
      obtain_dep ⟨n,nw,fs,ft,x,_,y,_,xy,sx,ty⟩ := (sat s t).mp ht
      obtain_dep ⟨m,_,fs',fu,x',_,y',yB,xy',sx',uy'⟩ := (sat s u).mp hu
      have eq := (fn0_function_l kp fs').2.1.eq z.1 (fn0_function_l kp fs).2.1
      subst m
      have fy' := (hB.2 y').mp yB
      exact (((ds_restrict_iff_l I (fn0_function_l kp ft) fy'.1).mpr
        (transfer nw fs ft xy xy' sx sx' ty)).eq z.1
        ((ds_restrict_iff_l I (fn0_function_l kp fu) fy'.1).mpr uy')))
    (fun s t _ ht => by
      obtain_dep ⟨n,nw,_,ft,_⟩ := (sat s t).mp ht
      exact (hF t).mpr ⟨n,nw,fn0_function_l kp ft⟩)
  have get {s t : M.Domain} (h : Rd_entry_d s t g) := (sat s t).mp ((graph s t).mp h).2
  have eval {x y : M.Domain} (xy : Rd_entry_d x y f) : Pf_eval_d g x y := by
    intro s t st sx
    obtain_dep ⟨n,nw,fs,ft,_,_,_,_,uv,su,tv⟩ := get st
    exact transfer nw fs ft uv xy su sx tv
  refine ⟨g,⟨fg,?_,?_⟩,fun _ _ => eval⟩
  · intro s t n st _ fs
    obtain_dep ⟨m,_,fs',ft,_⟩ := get st
    exact ((fn0_function_l kp fs').2.1.eq z.1 (fn0_function_l kp fs).2.1) ▸ ft
  · intro s t u v st uv su
    obtain_dep ⟨n,_,fs,ft,_⟩ := get st
    obtain_dep ⟨m,_,fu,fv,x,_,y,yB,xy,ux,vy⟩ := get uv
    have tx := eval xy s t st (fun p hp => ux p (su p hp))
    have nm : M.MemberSubset n m := by
      intro i hi
      obtain_dep ⟨a,_,p,ip,hp⟩ := fs.2.1 i hi
      exact (fu.bound_l ⟨p,ip,su p hp⟩).1
    have f := ((hB.2 y).mp yB).1
    exact ds_prefix_mono_l I (fn0_function_l kp ft) (fn0_function_l kp fv).1
      ((ds_restrict_iff_l I (fn0_function_l kp ft) f).mpr tx)
      ((ds_restrict_iff_l I (fn0_function_l kp fv) f).mpr vy) nm

/-- 同一长度的两个实际前缀沿有限图精确配对。 -/
theorem Pf_map_d.cut_l {ω F g x y n : M.Domain} (h : Pf_map_d I ω F g) (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω ω F) (fx : Fn0_d ω ω x)
    (ev : Pf_eval_d g x y) (nw : M.mem n ω) :
    ∃ s t, Fn0_d n ω s ∧ Fn0_d n ω t ∧ M.MemberSubset s x ∧ M.MemberSubset t y ∧ Rd_entry_d s t g := by
  let kp := ZF.modelsKP z
  have f := fn0_function_l kp fx
  obtain_dep ⟨s,fs,sc,_⟩ := ds_prefix_l I z hw f nw
  obtain_dep ⟨t,_,st⟩ := h.function.2.2 s ((space s).mpr ⟨n,nw,fs⟩)
  have sx := (ds_restrict_iff_l I fs f.1).mp sc
  exact_pack ⟨s,t,fn0_of_function_l kp fs,h.length s t n st nw (fn0_of_function_l kp fs),sx,ev s t st sx,st⟩

private set_predicate Pf_value_row_d / pf_value_row_m (F g x i v) in M :=
  ⟪∃ s ∈ F, ∃ t ∈ F, s ⊆ x ∧ rd_entry0_sat_l(s,t,g) ∧ rd_entry0_sat_l(i,v,t)⟫

/-- 有限图在任何拥有该图的背景中都能求值。使用相容前缀的并，
    不要求输入已经在原先构造规约的实数域中。 -/
theorem Pf_map_d.eval_exists_l {ω F g x : M.Domain} (h : Pf_map_d I ω F g) (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω ω F) (fx : Fn0_d ω ω x) : ∃ y, Fn0_d ω ω y ∧ Pf_eval_d g x y := by
  let kp := ZF.modelsKP z
  let o := hw.isOrdinal kp
  let X := fn0_function_l kp fx
  let ρ : Env M 3 := ⟨fun i => [F,g,x].get i,fun _ => x⟩
  let φ : BinarySchema 3 := {code := closedₛ pf_value_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  have sat i v : φ.denote ρ i v ↔ Pf_value_row_d F g x i v := readₛ pf_value_row_sat_l z.1 ..
  have cut {n s t : M.Domain} (nw : M.mem n ω) (fs : M.IsSetFunctionFromTo I s n ω)
      (st : Rd_entry_d s t g) := h.length s t n st nw (fn0_of_function_l kp fs)
  have comp {s s' n n' : M.Domain} (fs : M.IsSetFunctionFromTo I s n ω)
      (fs' : M.IsSetFunctionFromTo I s' n' ω) (sx : M.MemberSubset s x) (sx' : M.MemberSubset s' x) :
      M.MemberSubset n n' → M.MemberSubset s s' :=
    ds_prefix_mono_l I fs fs'.1 ((ds_restrict_iff_l I fs X.1).mpr sx) ((ds_restrict_iff_l I fs' X.1).mpr sx')
  obtain_dep ⟨y,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := ω) (target := ω)
    (fun i iw => by
      obtain_dep ⟨n,in₀,nw⟩ := hw.1.2 i iw
      obtain_dep ⟨s,fs,sc,_⟩ := ds_prefix_l I z hw X nw
      have sF := (space s).mpr ⟨n,nw,fs⟩
      obtain_dep ⟨t,tF,st⟩ := h.function.2.2 s sF
      obtain_dep ⟨a,_,ia⟩ := (cut nw fs st).2.1 i in₀.predecessor_mem
      exact ⟨a,(sat i a).mpr ⟨s,sF,t,tF,(ds_restrict_iff_l I fs X.1).mp sc,st,ia⟩⟩)
    (fun i _ a b ha hb => by
      obtain_dep ⟨s,sF,t,_,sx,st,ia⟩ := (sat i a).mp ha
      obtain_dep ⟨s',sF',t',_,sx',st',ib⟩ := (sat i b).mp hb
      obtain_dep ⟨n,nw,fs⟩ := (space s).mp sF
      obtain_dep ⟨n',nw',fs'⟩ := (space s').mp sF'
      have ft := fn0_function_l kp (cut nw fs st)
      have ft' := fn0_function_l kp (cut nw' fs' st')
      have compare {a b u v t t' : M.Domain} (fn : M.IsSetFunction I t') (uv : Rd_entry_d u t g)
          (uv' : Rd_entry_d v t' g) (sub : M.MemberSubset u v) (ia : Rd_entry_d i a t)
          (ib : Rd_entry_d i b t') : a = b := by
        obtain_dep ⟨p,ip,pt⟩ := ia
        exact fn.2 i a b ⟨p,ip,h.mono _ _ _ _ uv uv' sub p pt⟩ ib
      rcases o.wellOrder.linear.compare n nw n' nw' with eq | lt | gt
      · exact compare ft'.1 st st' (comp fs fs' sx sx' (fun j hj => (eq j).mp hj)) ia ib
      · exact compare ft'.1 st st' (comp fs fs' sx sx' ((o.mem nw').transitive.memberSubset lt)) ia ib
      · exact (compare ft.1 st' st (comp fs' fs sx' sx ((o.mem nw).transitive.memberSubset gt)) ib ia).symm)
    (fun i v _ hv => by
      obtain_dep ⟨s,sF,t,_,_,st,iv⟩ := (sat i v).mp hv
      obtain_dep ⟨n,nw,fs⟩ := (space s).mp sF
      exact ((cut nw fs st).bound_l iv).2)
  refine ⟨y,fn0_of_function_l kp fn,fun s t st sx p pt => ?_⟩
  have sF := h.function.input_mem_of_pairMember st
  have tF := h.function.output_mem_of_pairMember st
  obtain_dep ⟨n,nw,fs⟩ := (space s).mp sF
  have ft := cut nw fs st
  obtain_dep ⟨i,inn,v,_,iv⟩ := ft.1 p pt
  obtain_dep ⟨q,iq,qy⟩ := (graph i v).mpr ⟨o.transitive n nw i inn,(sat i v).mpr ⟨s,sF,t,tF,sx,st,⟨p,iv,pt⟩⟩⟩
  exact kpair_unique_l M z.1 iq iv ▸ qy

/-- 同一个输入在固定前缀图上至多有一个实际实数值。 -/
theorem Pf_map_d.eval_unique_l {ω F g x y y' : M.Domain} (h : Pf_map_d I ω F g) (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω ω F) (fx : Fn0_d ω ω x) (fy : Fn0_d ω ω y) (fy' : Fn0_d ω ω y')
    (ev : Pf_eval_d g x y) (ev' : Pf_eval_d g x y') : y = y' := by
  let kp := ZF.modelsKP z
  have yf := fn0_function_l kp fy
  have yf' := fn0_function_l kp fy'
  have transfer (i v : M.Domain) (iw : M.mem i ω) : Rd_entry_d i v y ↔ Rd_entry_d i v y' := by
    obtain_dep ⟨n,suc,nw⟩ := hw.1.2 i iw
    obtain_dep ⟨s,t,_,ft,sx,ty,st⟩ := h.cut_l z hw space fx ev nw
    have f := fn0_function_l kp ft
    have a := ((ds_restrict_iff_l I f yf.1).mpr ty).2 i v
    have b := ((ds_restrict_iff_l I f yf'.1).mpr (ev' s t st sx)).2 i v
    exact ⟨fun iv => (b.mp (a.mpr ⟨suc.predecessor_mem,iv⟩)).2,
      fun iv => (a.mp (b.mpr ⟨suc.predecessor_mem,iv⟩)).2⟩
  exact yf.1.1.eq_of_pairMember_iff z.1 yf'.1.1 (fun i v =>
    ⟨fun iv => (transfer i v (fy.bound_l iv).1).mp iv,fun iv => (transfer i v (fy'.bound_l iv).1).mpr iv⟩)

end YesMetaZFC.SetTheory.Descriptive
