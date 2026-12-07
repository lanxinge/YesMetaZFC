import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalPower
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel

/-! # 正规有限幂后继的实际函数截面 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在后继元数上忘去末坐标的实际投影。 -/
theorem nm_last_projection_l {κ n m D E : M.Domain} (succ : M.SuccessorOf m n)
    (hd : ∀ s, M.mem s D ↔ Fn0_d n κ s) (he : ∀ z, M.mem z E ↔ Fn0_d m κ z) :
    ∃ e t, Fn0_d n m e ∧ (∀ i j, Rd_entry_d i j e ↔ M.mem i n ∧ i = j) ∧ Fn0_d E D t ∧
      (∀ z s, Rd_entry_d z s t ↔ M.mem z E ∧ Cp0_d n m κ e z s) ∧
      ∀ z s a, M.mem z E → M.mem s D → Nm_append_d Z n s a z → Rd_entry_d z s t := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨e,fn,id⟩ := fn0_identity_l kp n
  have fe := fn.mono_target_l fun i hi => (succ i).mpr (Or.inl hi)
  obtain_dep ⟨t,ft,read⟩ := cp0_projection_l kp fe he hd
  exact_pack ⟨e,t,fe,id,ft,read,fun z s a hz hs app =>
    (read z s).mpr ⟨hz,nm_append_prefix_l Z succ id ((hd s).mp hs) app⟩⟩

set_predicate Nm_curry_value_d / nm_curry_value_m (n κ X f s h) in M using I, Z, Z.1 :=
  ⟪fn0_sat_l(κ,X,h) ∧ ∀ a x, esp_entry(a,x,h) ↔
    a ∈ κ ∧ ∃ t, Nm_append_d(n,s,a,t) ∧ esp_entry(t,x,f)⟫

/-- 同一末坐标分解的任意一族截面可拼回后继元数上的全函数。 -/
theorem nm_uncurry_l {κ n m D E X H g : M.Domain} (hn : M.IsOrdinal n) (hm : M.SuccessorOf m n)
    (hd : ∀ s, M.mem s D ↔ Fn0_d n κ s) (he : ∀ s, M.mem s E ↔ Fn0_d m κ s)
    (fg : M.IsSetFunctionFromTo I g D H) (hh : M.IsFunctionSpace I H κ X) :
    ∃ f, Fn0_d E X f ∧ ∀ s h, Rd_entry_d s h g ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X f s h := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [n,κ,g].get i,fun _ => n⟩
  let φ : BinarySchema 3 := {code := closedₛ .existsE (Formula.existsMem (.bound 4) (.existsE (.conj
    (nm_append_m (.bound 5) (.bound 2) (.bound 1) (.bound 4))
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 7)) (rd_entry0_m (.bound 1) (.bound 3) .newest)))))}
  have sat t x : φ.denote ρ t x ↔ ∃ s a h, M.mem a κ ∧ Nm_append_d Z n s a t ∧
      Rd_entry_d s h g ∧ Rd_entry_d a x h := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,nm_append_sat_l Z,rd_entry0_sat_l Z.1]
    constructor
    · rintro ⟨s,a,ha,h,app,sh,ax⟩
      exact_pack ⟨s,a,h,ha,app,sh,ax⟩
    · rintro ⟨s,a,h,ha,app,sh,ax⟩
      exact_pack ⟨s,a,ha,h,app,sh,ax⟩
  have unique {s u a b t : M.Domain} (hs : M.mem s D) (hu : M.mem u D)
      (p : Nm_append_d Z n s a t) (q : Nm_append_d Z n u b t) : s = u ∧ a = b := by
    have fs := (hd s).mp hs
    have fu := (hd u).mp hu
    have nt {i} (hi : M.mem i n) (e : i = n) : False := KP.mem_irrefl_d kp n (e ▸ hi)
    refine ⟨fs.ext_l Z.1 fu (fun i hi => ?_),p.1.2 n a b ((p.2 n a).mpr (Or.inr ⟨rfl,rfl⟩))
      ((q.2 n b).mpr (Or.inr ⟨rfl,rfl⟩))⟩
    obtain_dep ⟨x,_,ix⟩ := fs.2.1 i hi
    exact ⟨x,ix,((q.2 i x).mp ((p.2 i x).mpr (Or.inl ix))).elim id (fun h => (nt hi h.1).elim)⟩
  obtain_dep ⟨f,ff,table⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := E) (target := X) (by
    intro t ht
    obtain_dep ⟨s,a,fs,ha,app⟩ := nm_append_split_l Z hm ((he t).mp ht)
    obtain_dep ⟨h,hh',sh⟩ := fg.2.2 s ((hd s).mpr fs)
    obtain_dep ⟨x,_,ax⟩ := ((hh h).mp hh').2.2 a ha
    exact ⟨x,(sat t x).mpr ⟨s,a,h,ha,app,sh,ax⟩⟩) (by
    intro t _ x y hx hy
    obtain_dep ⟨s,a,h,_,app,sh,ax⟩ := (sat t x).mp hx
    obtain_dep ⟨u,b,k,_,app',uk,by₀⟩ := (sat t y).mp hy
    obtain ⟨rfl,rfl⟩ := unique (fg.input_mem_of_pairMember sh) (fg.input_mem_of_pairMember uk) app app'
    have e := fg.1.2 s h k sh uk
    exact ((hh h).mp (fg.output_mem_of_pairMember sh)).1.2 a x y ax (e.symm ▸ by₀)) (by
    intro t x _ hx
    obtain_dep ⟨_,_,h,_,_,sh,ax⟩ := (sat t x).mp hx
    exact ((hh h).mp (fg.output_mem_of_pairMember sh)).output_mem_of_pairMember ax)
  refine ⟨f,fn0_of_function_l kp ff,fun s h => ?_⟩
  have read {h} (sh : Rd_entry_d s h g) : Nm_curry_value_d Z n κ X f s h := by
    have sd := fg.input_mem_of_pairMember sh
    have fh := (hh h).mp (fg.output_mem_of_pairMember sh)
    refine ⟨fn0_of_function_l kp fh,fun a x => ⟨?_,?_⟩⟩
    · intro ax
      have ha := fh.input_mem_of_pairMember ax
      obtain_dep ⟨t,app,ft⟩ := nm_append_full_l Z hn hm ((hd s).mp sd) ha
      exact ⟨ha,t,app,(table t x).mpr ⟨(he t).mpr ft,(sat t x).mpr ⟨s,a,h,ha,app,sh,ax⟩⟩⟩
    · rintro ⟨ha,t,app,tx⟩
      obtain_dep ⟨u,b,k,_,app',uk,bx⟩ := (sat t x).mp ((table t x).mp tx).2
      obtain ⟨rfl,rfl⟩ := unique sd (fg.input_mem_of_pairMember uk) app app'
      exact (fg.1.2 s h k sh uk).symm ▸ bx
  refine ⟨fun sh => ⟨fg.input_mem_of_pairMember sh,read sh⟩,?_⟩
  rintro ⟨sd,fh,hs⟩
  obtain_dep ⟨k,_,sk⟩ := fg.2.2 s sd
  have hk := read sk
  have eq := (fn0_function_l kp hk.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l kp fh).1.1
    (fun a x => (hk.2 a x).trans (hs a x).symm)
  exact eq ▸ sk

/-- 把后继元数上的全函数拆成旧元数组索引的一族实际单坐标函数。 -/
theorem nm_curry_l {κ n m D E X H f : M.Domain} (hn : M.IsOrdinal n) (hm : M.SuccessorOf m n)
    (hd : ∀ s, M.mem s D ↔ Fn0_d n κ s) (he : ∀ s, M.mem s E ↔ Fn0_d m κ s)
    (hf : Fn0_d E X f) (hh : M.IsFunctionSpace I H κ X) :
    ∃ g, M.IsSetFunctionFromTo I g D H ∧
      ∀ s h, Rd_entry_d s h g ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X f s h := by
  let kp := ZF.modelsKP Z
  have one s (hs : M.mem s D) : ∃ h, M.mem h H ∧ Nm_curry_value_d Z n κ X f s h := by
    let ρ : Env M 3 := ⟨fun i => [n,s,f].get i,fun _ => n⟩
    let φ : BinarySchema 3 := { code := closedₛ .existsE (.conj
      (nm_append_m (.bound 3) (.bound 4) (.bound 2) .newest) (rd_entry0_m .newest (.bound 1) (.bound 5))) }
    have sat a x : φ.denote ρ a x ↔ ∃ t, Nm_append_d Z n s a t ∧ Rd_entry_d t x f := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        nm_append_sat_l Z,rd_entry0_sat_l Z.1]
      rfl
    have total a (ha : M.mem a κ) := nm_append_full_l Z hn hm ((hd s).mp hs) ha
    obtain_dep ⟨h,fh,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := κ) (target := X) (by
      intro a ha
      obtain_dep ⟨t,app,ft⟩ := total a ha
      obtain_dep ⟨x,_,tx⟩ := hf.2.1 t ((he t).mpr ft)
      exact ⟨x,(sat a x).mpr ⟨t,app,tx⟩⟩) (by
      intro a ha x y hx hy
      obtain_dep ⟨t,app,tx⟩ := (sat a x).mp hx
      obtain_dep ⟨u,app',uy⟩ := (sat a y).mp hy
      exact (fn0_function_l kp hf).1.2 t x y tx ((app.unique_l Z app') ▸ uy)) (by
      intro a x ha hx
      obtain_dep ⟨t,_,tx⟩ := (sat a x).mp hx
      exact (hf.bound_l tx).2)
    exact ⟨h,(hh h).mpr fh,fn0_of_function_l kp fh,fun a x => (read a x).trans (and_congr_right fun _ => sat a x)⟩
  let ρ : Env M 4 := ⟨fun i => [n,κ,X,f].get i,fun _ => n⟩
  let φ : BinarySchema 4 := {code := closedₛ nm_curry_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  have sat s h : φ.denote ρ s h ↔ Nm_curry_value_d Z n κ X f s h := readₛ nm_curry_value_sat_l Z ..
  obtain_dep ⟨g,fg,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := H)
    (fun s hs => (one s hs).imp fun _ h => (sat s _).mpr h.2) (by
      intro s hs h h' sh sh'
      obtain_dep ⟨fh,read⟩ := (sat s h).mp sh
      obtain_dep ⟨fh',read'⟩ := (sat s h').mp sh'
      exact (fn0_function_l kp fh).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l kp fh').1.1
        (fun a x => (read a x).trans (read' a x).symm))
    (fun s h _ sh => (hh h).mpr (fn0_function_l kp ((sat s h).mp sh).1))
  exact ⟨g,fg,fun s h => (read s h).trans (and_congr_right fun _ => sat s h)⟩

/-- 等号和成员关系在两个实际函数截面上的正规超幂比较，精确给出
原后继有限幂的比较。外层始终是原测度的旧元数有限幂。 -/
theorem nm_curry_atom_l (b : Bool) {ω κ U n m D E V W S X H R f g f' g' : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) (space : Fseq_space_d I ω κ S)
    (hd : ∀ s, M.mem s D ↔ Fn0_d n κ s) (he : ∀ s, M.mem s E ↔ Fn0_d m κ s)
    (v : Nm_power_d Z n D U V) (w : Nm_power_d Z m E U W)
    (ff : M.IsSetFunctionFromTo I f' D H) (fg : M.IsSetFunctionFromTo I g' D H)
    (cf : ∀ s h, Rd_entry_d s h f' ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X f s h)
    (cg : ∀ s h, Rd_entry_d s h g' ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X g s h) :
    (∃ A, M.mem A W ∧ ∀ t, M.mem t A → Rp_atom_d I b X R f g t) ↔
    ∃ B, M.mem B V ∧ ∀ s, M.mem s B → ∃ h, M.mem h H ∧ ∃ k, M.mem k H ∧
      Rd_entry_d s h f' ∧ Rd_entry_d s k g' ∧ ∃ A, M.mem A U ∧ ∀ a, M.mem a A → Rp_atom_d I b X R h k a := by
  let kp := ZF.modelsKP Z
  have on := hw.members_areOrdinals kp n hn
  have mn : M.mem m ω := by
    obtain_dep ⟨j,sj,hj⟩ := hw.1.2 n hn
    exact sj.eq Z.1 hm ▸ hj
  have old := nm_power_ultra_l Z hw hκ wκ measure hn hd v
  have new := nm_power_ultra_l Z hw hκ wκ measure mn he w
  let ρ : Env M 4 := ⟨fun i => [g,f,R,X].get i,fun _ => X⟩
  let φ : UnarySchema 4 := {code := closedₛ rp_atom_m (𝒞 := kpair_convention_l) b (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d Z φ ρ E
  have read t : M.mem t C ↔ M.mem t E ∧ Rp_atom_d I b X R f g t := (sep t).trans
    (and_congr_right fun _ => readₛ rp_atom_sat_l I Z.1 b ..)
  have ce : M.MemberSubset C E := fun t h => ((read t).mp h).1
  obtain_dep ⟨J,sections⟩ := nm_section_exists_l Z (κ := κ) (n := n) (R := C) (U := U) (S := S)
  obtain_dep ⟨B,bs⟩ := KP.intersection_exists_d kp D J
  have bd : M.MemberSubset B D := fun s h => ((bs s).mp h).1
  have local_read {s h k : M.Domain} (sh : Rd_entry_d s h f') (sk : Rd_entry_d s k g') :
      M.mem s B ↔ ∃ A, M.mem A U ∧ ∀ a, M.mem a A → Rp_atom_d I b X R h k a := by
    obtain_dep ⟨sd,_,fh⟩ := (cf s h).mp sh
    obtain_dep ⟨_,_,fk⟩ := (cg s k).mp sk
    obtain_dep ⟨L,fiber⟩ := nm_fiber_exists_l Z (κ := κ) (n := n) (s := s) (R := C)
    have values a (ha : M.mem a κ) : M.mem a L ↔ Rp_atom_d I b X R h k a := by
      obtain_dep ⟨t,app,ft⟩ := nm_append_full_l Z on hm ((hd s).mp sd) ha
      have reads {u w : M.Domain} (table : ∀ a x, Rd_entry_d a x u ↔
          M.mem a κ ∧ ∃ t, Nm_append_d Z n s a t ∧ Rd_entry_d t x w) x :
          Rd_entry_d a x u ↔ Rd_entry_d t x w := by
        refine ⟨?_,fun tx => (table a x).mpr ⟨ha,t,app,tx⟩⟩
        intro ax
        obtain_dep ⟨_,q,hq,qx⟩ := (table a x).mp ax
        exact app.unique_l Z hq ▸ qx
      constructor
      · intro al
        obtain_dep ⟨_,q,aq,qC⟩ := (fiber a).mp al
        have ht := app.unique_l Z aq
        obtain_dep ⟨_,x,hx,y,hy,tx,ty,xy⟩ := (read t).mp (ht ▸ qC)
        exact_pack ⟨x,hx,y,hy,(reads fh x).mpr tx,(reads fk y).mpr ty,xy⟩
      · rintro ⟨x,hx,y,hy,ax,ay,xy⟩
        exact (fiber a).mpr ⟨ha,t,app,(read t).mpr ⟨(he t).mpr ft,x,hx,y,hy,(reads fh x).mp ax,(reads fk y).mp ay,xy⟩⟩
    have sl := (space s).mpr ⟨n,hn,fn0_function_l kp ((hd s).mp sd)⟩
    constructor
    · intro sb
      obtain_dep ⟨A,hA,as⟩ := ((sections s).mp ((bs s).mp sb).2).2
      have eq := Z.1.eq_of_same_members L A (fun a => (fiber a).trans (as a).symm)
      exact ⟨L,eq ▸ hA,fun a ha => (values a ((fiber a).mp ha).1).mp ha⟩
    · rintro ⟨A,hA,as⟩
      have lu := measure.ultra.1.2.2.1 A L hA (fun a ha => (values a (measure.ultra.1.1 A hA a ha)).mpr
        (as a ha)) (fun a ha => ((fiber a).mp ha).1)
      exact (bs s).mpr ⟨sd,(sections s).mpr ⟨sl,L,lu,fiber⟩⟩
  have wide : M.mem C W ↔ ∃ A, M.mem A W ∧ ∀ t, M.mem t A → Rp_atom_d I b X R f g t := by
    refine ⟨fun h => ⟨C,h,fun t ht => ((read t).mp ht).2⟩,?_⟩
    rintro ⟨A,hA,as⟩
    exact new.1.2.2.1 A C hA (fun t ht => (read t).mpr ⟨new.1.1 A hA t ht,as t ht⟩) ce
  have narrow : M.mem B V ↔ ∃ Q, M.mem Q V ∧ ∀ s, M.mem s Q → ∃ h, M.mem h H ∧ ∃ k, M.mem k H ∧
      Rd_entry_d s h f' ∧ Rd_entry_d s k g' ∧ ∃ A, M.mem A U ∧ ∀ a, M.mem a A → Rp_atom_d I b X R h k a := by
    refine ⟨fun h => ⟨B,h,fun s sb => ?_⟩,?_⟩
    · obtain_dep ⟨h,hh,sh⟩ := ff.2.2 s (bd s sb)
      obtain_dep ⟨k,hk,sk⟩ := fg.2.2 s (bd s sb)
      exact_pack ⟨h,hh,k,hk,sh,sk,local_read sh sk |>.mp sb⟩
    · rintro ⟨Q,hQ,qs⟩
      exact old.1.2.2.1 Q B hQ (fun s hs => by
        obtain_dep ⟨h,_,k,_,sh,sk,r⟩ := qs s hs
        exact (local_read sh sk).mpr r) bd
  refine wide.symm.trans ((w C).trans ((and_iff_right ce).trans ((nm_fubini_l Z hw hκ wκ measure hn hm space sections).trans ?_)))
  refine Iff.trans ?_ narrow
  refine ⟨fun ⟨A,hA,as⟩ => (v B).mpr ⟨bd,A,hA,fun s fs si => (bs s).mpr
    ⟨(hd s).mpr (fs.mono_target_l (measure.ultra.1.1 A hA)),as s fs si⟩⟩,?_⟩
  intro h
  obtain_dep ⟨_,A,hA,as⟩ := (v B).mp h
  exact ⟨A,hA,fun s fs si => ((bs s).mp (as s fs si)).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
