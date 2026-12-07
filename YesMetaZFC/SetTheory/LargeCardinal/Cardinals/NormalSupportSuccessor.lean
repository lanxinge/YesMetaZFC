import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportQuotient

/-! # 有限支撑商后继的二元 Łoś 方程 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实际枚举和原支撑赋值之间来回搬运，实现同一正色量词。 -/
theorem nm_cmp_color_l {ω κ ℓ U S G X t u L A n e B : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (ht : Nm_term_d Z ω ℓ G t) (hu : Nm_term_d Z ω ℓ G u)
    (hn : M.mem n ω) (ae : M.IsSetBijectionFromTo I e n A) (ei : M.IsIncreasingOrdinalSequence I e n)
    (aℓ : M.MemberSubset A ℓ)
    (covers : ∀ d f s, (d = t ∨ d = u) → KPair_d M d f s → ∀ j a, Rd_entry_d j a s → M.mem a A)
    (color : ∀ z, M.mem z B ↔ M.mem z S ∧ Nm_color_d κ A e L t u z) :
    Nm_cmp_d Z U L t u ↔ Nm_large_d Z n B U := by
  let kp := ZF.modelsKP Z
  have cover {p H d : M.Domain} (fp : M.IsSetFunctionFromTo I p A H) (hd : d = t ∨ d = u) :
      ∀ f s, KPair_d M d f s → Nm_cover_d p s := fun f s ds i a ia =>
    (fp.2.2 a (covers d f s hd ds i a ia)).imp fun _ h => h.2
  constructor
  · rintro ⟨H,hH,pos⟩
    refine ⟨H,hH,fun z fz iz => ?_⟩
    have zf := fn0_function_l kp fz
    obtain_dep ⟨r,ar,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I ae
    obtain_dep ⟨p,fp,graph⟩ := ZF.exists_compositionFunction Z I ar.1.1 zf
    have pair i a b (ia : Rd_entry_d i a e) : Rd_entry_d i b z ↔ Rd_entry_d a b p := by
      refine ⟨fun ib => (graph a b).mpr ⟨ae.1.1.output_mem_of_pairMember ia,i,(inv a i).mpr ia,ib⟩,?_⟩
      intro ab
      obtain_dep ⟨_,j,aj,jb⟩ := (graph a b).mp ab
      exact ae.1.2 j i a ((inv a j).mp aj) ia ▸ jb
    have pi : Bl_place_d Z H p := by
      refine ⟨⟨A,fp⟩,?_⟩
      intro a b x y ab ax by₀
      obtain_dep ⟨i,hi,ia⟩ := ae.2 a (fp.input_mem_of_pairMember ax)
      obtain_dep ⟨j,hj,jb⟩ := ae.2 b (fp.input_mem_of_pairMember by₀)
      have ij := nm_inc_reflect_l Z hℓ ei hi hj (aℓ b (fp.input_mem_of_pairMember by₀)) ia jb ab
      exact iz.2 i hi j hj ij x y ((pair i a x ia).mpr ax) ((pair j b y jb).mpr by₀)
    have sub := measure.ultra.1.1 H hH
    obtain_dep ⟨x,_,ex⟩ := nm_eval_l Z space funs ht sub fp (cover fp (Or.inl rfl))
    obtain_dep ⟨y,_,ey⟩ := nm_eval_l Z space funs hu sub fp (cover fp (Or.inr rfl))
    exact (color z).mpr ⟨(space z).mpr ⟨n,hn,zf.mono_target_l I sub⟩,
      p,x,y,fn0_of_function_l kp (fp.mono_target_l I sub),pair,ex,ey,
      pos.eval_l Z pi (cover fp (Or.inl rfl)) (cover fp (Or.inr rfl)) ex ey⟩
  · rintro ⟨H,hH,pos⟩
    apply nm_cmp_of_samples_l Z hw hκ hℓ measure space funs ht hu
    intro J hJ
    obtain_dep ⟨K,hK,kh,kj⟩ := measure.ultra.1.2.2.2 H J hH hJ
    obtain_dep ⟨r,ar⟩ := ZF.exists_inverseBijection Z I ae
    obtain_dep ⟨p,fp,pi⟩ := nm_support_place_l Z hw wκ hκ hℓ measure ⟨n,hn,r,ar.1⟩ aℓ hK
    obtain_dep ⟨z,fz,graph⟩ := ZF.exists_compositionFunction Z I ae.1.1 fp
    have pair i a b (ia : Rd_entry_d i a e) : Rd_entry_d i b z ↔ Rd_entry_d a b p := by
      refine (graph i b).trans ⟨?_,fun ab => ⟨ae.1.1.input_mem_of_pairMember ia,a,ia,ab⟩⟩
      rintro ⟨_,c,ic,cb⟩
      exact ae.1.1.1.2 i c a ic ia ▸ cb
    have sub := measure.ultra.1.1 K hK
    have zi : M.IsIncreasingOrdinalSequence I z n := by
      refine ⟨⟨⟨ei.1.1.1,fz.1,fz.2.1⟩,fun _ _ a ia => hκ.mem (sub a (fz.output_mem_of_pairMember ia))⟩,?_⟩
      intro i hi j hj ij a b ia jb
      obtain_dep ⟨_,c,ic,ca⟩ := (graph i a).mp ia
      obtain_dep ⟨_,d,jd,db⟩ := (graph j b).mp jb
      exact pi.2 c d a b (ei.2 i hi j hj ij c d ic jd) ca db
    obtain_dep ⟨x,_,ex⟩ := nm_eval_l Z space funs ht sub fp (cover fp (Or.inl rfl))
    obtain_dep ⟨y,_,ey⟩ := nm_eval_l Z space funs hu sub fp (cover fp (Or.inr rfl))
    have xy := (nm_color_read_l Z space funs ht hu ae.2 (fn0_of_function_l kp (fp.mono_target_l I sub))
      pair covers ex ey).mp ((color z).mp (pos z (fn0_of_function_l kp (fz.mono_target_l I kh)) zi)).2
    exact_pack ⟨p,x,y,Bl_place_d.mono_l Z pi kj,cover fp (Or.inl rfl),cover fp (Or.inr rfl),ex,ey,xy⟩

/-- 将后继项的公共支撑拆成同一旧支撑与一个末标签。 -/
theorem nm_support_successor_chart_l {ω G α β : M.Domain} (hw : M.IsOmega ω)
    (hα : M.IsOrdinal α) (succ : M.SuccessorOf β α) {k : Nat} (row : Fin k → M.Domain)
    (terms : ∀ i, Nm_term_d Z ω β G (row i)) :
    ∃ A D n m e v, M.MemberSubset A α ∧ M.mem n ω ∧ M.SuccessorOf m n ∧
      (∀ a, M.mem a D ↔ M.mem a A ∨ a = α) ∧ M.IsSetBijectionFromTo I e n A ∧
      Nm_append_d Z n e α v ∧ M.IsSetBijectionFromTo I v m D ∧
      M.IsIncreasingOrdinalSequence I e n ∧ M.IsIncreasingOrdinalSequence I v m ∧
      ∀ j f s, KPair_d M (row j) f s → ∀ i a, Rd_entry_d i a s → M.mem a D := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨D₀,fin,dβ,scope⟩ := nm_term_scopes_l Z hw row terms
  obtain_dep ⟨A,aA⟩ := KP.intersection_exists_d kp D₀ α
  have aα : M.MemberSubset A α := fun a ha => ((aA a).mp ha).2
  have finA := ZF.finite_subset_l I Z fin (fun a ha => ((aA a).mp ha).1)
  obtain_dep ⟨D,hD⟩ := KP.exists_insert kp A α
  obtain_dep ⟨n,e,hn,eb,ei⟩ := nm_support_order_l Z hw hα finA aα
  obtain_dep ⟨m,sm,_⟩ := hw.1.2 n hn
  have ns := fn0_of_function_l kp (eb.1.1.mono_target_l I (fun a ha => (hD a).mpr (Or.inl ha)))
  obtain_dep ⟨v,vapp,fv,vi⟩ := nm_append_l Z (hw.members_areOrdinals kp n hn) sm ns ei
    ((hD α).mpr (Or.inr rfl)) hα (fun i a ia => aα a (eb.1.1.output_mem_of_pairMember ia))
  have vb : M.IsSetBijectionFromTo I v m D := by
    have vf := fn0_function_l kp fv
    refine ⟨⟨vf,?_⟩,?_⟩
    · intro i j a ia ja
      have hi := vf.input_mem_of_pairMember ia
      have hj := vf.input_mem_of_pairMember ja
      rcases vi.1.1.1.wellOrder.linear.compare i hi j hj with h | lt | gt
      · exact Z.1.eq_of_same_members i j h
      · exact (KP.mem_irrefl_d kp a (vi.2 i hi j hj lt a a ia ja)).elim
      · exact (KP.mem_irrefl_d kp a (vi.2 j hj i hi gt a a ja ia)).elim
    · intro a ha
      rcases (hD a).mp ha with aA | eq
      · obtain_dep ⟨i,hi,ia⟩ := eb.2 a aA
        exact ⟨i,(sm i).mpr (Or.inl hi),(vapp.2 i a).mpr (Or.inl ia)⟩
      · subst a
        exact ⟨n,sm.predecessor_mem,(vapp.2 n α).mpr (Or.inr ⟨rfl,rfl⟩)⟩
  refine_pack ⟨A,D,n,m,e,v,aα,hn,sm,hD,eb,vapp,vb,ei,vi,fun j f s ds i a ia => ?_⟩
  have a₀ := scope j f s ds i a ia
  rcases (succ a).mp (dβ a a₀) with h | h
  · exact (hD a).mpr (Or.inl ((aA a).mpr ⟨a₀,h⟩))
  · exact (hD a).mpr (Or.inr (Z.1.eq_of_same_members a α h))

/-- 后继的等号和成员关系在末坐标上取一次原正规测度的截面，
再由同一旧坐标上的比较决定。 -/
theorem nm_support_successor_l {ω κ U S G X α β t u L : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hα : M.IsOrdinal α) (succ : M.SuccessorOf β α)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (ht : Nm_term_d Z ω β G t) (hu : Nm_term_d Z ω β G u) :
    ∃ A D n m e v R B, M.MemberSubset A α ∧ M.mem n ω ∧ M.SuccessorOf m n ∧
      (∀ a, M.mem a D ↔ M.mem a A ∨ a = α) ∧ M.IsSetBijectionFromTo I e n A ∧
      Nm_append_d Z n e α v ∧ M.IsSetBijectionFromTo I v m D ∧
      (∀ z, M.mem z R ↔ M.mem z S ∧ Nm_color_d κ D v L t u z) ∧
      (∀ z, M.mem z B ↔ M.mem z S ∧ Nm_section_d Z κ n R U z) ∧
      (Nm_cmp_d Z U L t u ↔ Nm_large_d Z n B U) := by
  let kp := ZF.modelsKP Z
  have hβ := KP.successor_isOrdinal kp hα succ
  let row : Fin 2 → M.Domain := fun i => [t,u].get i
  have valid : ∀ i, Nm_term_d Z ω β G (row i) := Fin.cases ht (Fin.cases hu (fun i => i.elim0))
  obtain_dep ⟨A,D,n,m,e,v,aα,hn,sm,hD,eb,vapp,vb,_,vi,scope⟩ :=
    nm_support_successor_chart_l Z hw hα succ row valid
  obtain_dep ⟨R,colors⟩ := nm_color_exists_l Z (κ := κ) (A := D) (e := v) (L := L) (t := t) (u := u) (S := S)
  obtain_dep ⟨B,sections⟩ := nm_section_exists_l Z (κ := κ) (n := n) (R := R) (U := U) (S := S)
  have mω : M.mem m ω := by
    obtain_dep ⟨j,sj,hj⟩ := hw.1.2 n hn
    exact sj.eq Z.1 sm ▸ hj
  have cover d f s (hd : d = t ∨ d = u) (ds : KPair_d M d f s) i a (ia : Rd_entry_d i a s) : M.mem a D := by
    exact hd.elim (fun eq => scope 0 f s (show KPair_d M t f s from eq ▸ ds) i a ia)
      (fun eq => scope 1 f s (show KPair_d M u f s from eq ▸ ds) i a ia)
  refine_pack ⟨A,D,n,m,e,v,R,B,aα,hn,sm,hD,eb,vapp,vb,colors,sections,?_⟩
  refine (nm_cmp_color_l Z hw hκ wκ hβ measure space funs ht hu mω vb vi (fun a ha => ?_) cover colors).trans
    (nm_fubini_l Z hw hκ wκ measure hn sm space sections)
  rcases (hD a).mp ha with h | rfl
  · exact (succ a).mpr (Or.inl (aα a h))
  · exact succ.predecessor_mem

end YesMetaZFC.SetTheory.LargeCardinal
