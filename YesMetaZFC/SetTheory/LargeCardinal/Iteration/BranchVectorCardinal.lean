import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorRank
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.PowerFunction
import YesMetaZFC.SetTheory.CumulativeRegularCover
import YesMetaZFC.Tactic.Witness.Let

/-! # 为下降关系的秩统一选取根高度 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)

private set_predicate It_vpad_d / it_vpad_m (e f o b x) in M using Z.1 :=
  ⟪(∃ a, rd_entry0_sat_l(b,a,f) ∧ rd_entry0_sat_l(a,x,e)) ∨
    ((¬ ∃ a, rd_entry0_sat_l(b,a,f)) ∧ Formula.satisfies_extensionalEq_iff_eq(x,o))⟫

private set_predicate It_vcode_d / it_vcode_m (B P e o u v) in M using Z.1 :=
  ⟪∃ i f g, kpair0_sat_l(u,i,f) ∧ kpair0_sat_l(v,i,g) ∧ Fn0_d(B,P,g) ∧
    (∀ b x, rd_entry0_sat_l(b,x,g) ↔ b ∈ B ∧ It_vpad_d(e,f,o,b,x))⟫

end

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theoremₛ it_comp_inj_l {A B C f g h}
    (hf : M.IsSetFunctionFromTo I h A C)
    (spec : ∀ x z, M.PairMember I x z h ↔
      M.mem x A ∧ ∃ y, M.PairMember I x y f ∧ M.PairMember I y z g)
    (fi : M.IsSetInjectionFromTo I f A B) (gi : M.IsSetInjectionFromTo I g B C) :
    M.IsSetInjectionFromTo I h A C := by
  refine ⟨hf, fun x y z hx hy => ?_⟩
  obtain_dep ⟨_, m₁, xm₁, m₁z⟩ := (spec x z).mp hx
  obtain_dep ⟨_, m₂, ym₂, m₂z⟩ := (spec y z).mp hy
  exact fi.2 x y m₁ xm₁ ((gi.2 m₁ m₂ z m₁z m₂z).symm ▸ ym₂)

/-- 根高度可取 `Hartogs(𝒫(κ))`。κ 先覆盖给定的全部根参数以及枝集的编号长度。 -/
theoremₛ it_vector_rank_cover_l (CM : M.Models ZFC) {ω τ D}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal τ) (tD : M.mem τ D) :
    ∃ κ P μ η W, M.IsInfiniteCardinal I ω κ ∧ M.mem τ κ ∧ M.IsPowerSetOf P κ ∧
      M.IsInfiniteCardinal I ω μ ∧ M.IsCardinalOf I μ P ∧ M.IsHartogsNumber I η μ ∧
      M.IsRegularCardinal I η ∧ M.mem ω η ∧ V_d I η W ∧ M.mem D W := by
  obtain_dep ⟨κ,U,kreg,wκ,rU,du⟩ := ZFC.v_regular_cover_l I CM hw D
  have τκ := ZF.v_ordinal_height_l Z rU ord (v_transitive_l I rU D du τ tD)
  letₛ P := ⟪𝒫(κ)⟫ with pow
  obtain ⟨μ,card⟩ := ZFC.cardinal_rep_l I CM P
  letₛ a := ⟪κ ↪ P⟫ using I via (fun x hx =>
    (pow x).mpr (kreg.isCardinal.1.transitive.memberSubset hx)) with ai
  obtain_dep ⟨b,bi⟩ := card.2.symm Z I
  letₛ c := ⟪b ∘ a⟫ via ai, bi.1 with cf, ce
  have ci := it_comp_inj_l Z cf ce ai bi.1
  letₛ d := ⟪ω ↪ κ⟫ using I via (kreg.isCardinal.1.transitive.memberSubset wκ) with di
  have kinf : M.IsInfiniteCardinal I ω κ := ⟨kreg.isCardinal,d,di⟩
  have inf : M.IsInfiniteCardinal I ω μ := ⟨card.1,ZF.exists_compositionInjection Z I di ci⟩
  obtain ⟨η,hη⟩ := ZF.exists_hartogsNumber Z I μ
  have kη := (hη.2 κ kreg.isCardinal.1).mpr ⟨c,ci⟩
  have reg := ZFC.hartogs_regular_l I CM hw inf hη
  obtain_dep ⟨W,rank⟩ := ZF.v_exists_l I Z hη.1
  exact_pack ⟨κ,P,μ,η,W,kinf,τκ,pow,inf,card,hη,reg,hη.1.transitive κ kη ω wκ,rank,
    ZF.v_mono_l I Z rU rank (hη.1.transitive.memberSubset kη) D du⟩

/-- 将局部函数通过值编码补到固定域。默认值与原值是否碰撞由调用处检查。 -/
private theoremₛ it_vpad_l {B P e o D f γ β}
    (ei : M.IsSetInjectionFromTo I e β P) (sub : M.MemberSubset γ β)
    (oP : M.mem o P) (fn : Fn0_d D γ f) : ∃ g, Fn0_d B P g ∧
      ∀ b x, Rd_entry_d b x g ↔ M.mem b B ∧ It_vpad_d e f o b x := by
  let kp := ZF.modelsKP Z
  have gf := fn0_function_l kp fn
  letₛ g := ⟪b ∈ B ↦ x ∈ P | It_vpad_d(e, f, o, b, x)⟫ using I with gg, read
  case total =>
    intro b _
    classical
    by_cases bd : M.mem b D
    · obtain_dep ⟨a,ha,ba⟩ := fn.2.1 b bd
      obtain_dep ⟨x,_,ax⟩ := ei.1.2.2 a (sub a ha)
      exact ⟨x,(Or.inl ⟨a,ba,ax⟩)⟩
    · exact ⟨o,(Or.inr ⟨fun ⟨_,bx⟩ => bd (fn.bound_l bx).1,rfl⟩)⟩
  case unique =>
    intro b _ x y bx by₀
    rcases bx with ⟨a,ba,ax⟩ | ⟨nx,rfl⟩ <;>
      rcases by₀ with ⟨c,bc,cy⟩ | ⟨ny,rfl⟩
    · have eq := gf.1.2 b a c ba bc
      exact ei.1.1.2 c x y (eq ▸ ax) cy
    · exact (ny ⟨a,ba⟩).elim
    · exact (nx ⟨c,bc⟩).elim
    · rfl
  case bound =>
    exact fun b x _ bx => bx.elim
      (fun ⟨_,_,ax⟩ => ei.1.output_mem_of_pairMember ax) (fun h => h.2.symm ▸ oP)
  exact ⟨g,fn0_of_function_l kp gg,read⟩

/-- 每行的定义域由结点决定。把各行补到共同枝集，再用幂集值函数的编码控制载体大小。 -/
theoremₛ it_vector_size_l {ω γ B C κ P μ η}
    (hw) (ord : M.IsOrdinal γ) (gη : M.mem γ η)
    (kinf : M.IsInfiniteCardinal I ω κ) (pow : M.IsPowerSetOf P κ)
    (inf : M.IsInfiniteCardinal I ω μ) (card : M.IsCardinalOf I μ P) (har : M.IsHartogsNumber I η μ)
    (small : M.CardinalLessOrEqual I B κ)
    (carrier : ∀ u, M.mem u C ↔ It_vector_d ω γ B u) : M.CardinalLessOrEqual I C μ := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨a,ha⟩ := (har.2 γ ord).mp gη
  obtain_dep ⟨b,hb⟩ := card.2
  letₛ e := ⟪b ∘ a⟫ via ha, hb.1 with ef, ee
  have ei := it_comp_inj_l Z ef ee ha hb.1
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have oP := (pow o).mpr (fun x hx => (empty x hx).elim)
  letₛ F := ⟪B ⟶ P⟫ using I with space
  letₛ K := ⟪ω × F⟫ using I with prod
  letₛ (point) t := ⟪u ∈ C ↦ v ∈ K | It_vcode_d(B, P, e, o, u, v)⟫ using I with fn', edge
  case value =>
    intro u hu
    obtain_dep ⟨i, f, D, p, hi, fn, _⟩ := (carrier u).mp hu
    obtain_dep ⟨g, gg, read⟩ := it_vpad_l Z (B := B) ei (fun _ h => h) oP fn
    obtain_dep ⟨v, q⟩ := (I).total i g
    refine ⟨v, (prod v).mpr ⟨i, hi, g, (space g).mpr (fn0_function_l kp gg), q⟩,
      ⟨i, f, g, p, q, gg, read⟩, ?_⟩
    intro w hw₀
    obtain_dep ⟨j, f', g', p', q', gf', read'⟩ := hw₀
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M p p'
    have eq := gg.ext_l Z.1 gf' fun b hb => by
      obtain_dep ⟨a, _, ba⟩ := gg.2.1 b hb
      exact ⟨a, ba, (read' b a).mpr ((read b a).mp ba)⟩
    subst g'
    exact (I).unique q q'
  have inj : M.IsSetInjectionFromTo I t C K := by
    refine ⟨fn', ?_⟩
    intro u v w e₁ e₂
    obtain ⟨hu, cu⟩ := (edge u w).mp e₁
    obtain ⟨hv, cv⟩ := (edge v w).mp e₂
    obtain_dep ⟨i,f,g,p,q,gf,read⟩ := cu
    obtain_dep ⟨j,h,g',p',q',_,read'⟩ := cv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M q q'
    obtain_dep ⟨i',f',D,pu,_,ff,df⟩ := (carrier u).mp hu
    obtain_dep ⟨j',h',E,pv,_,fh,dh⟩ := (carrier v).mp hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p pu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p' pv
    have eD := Z.1.eq_of_same_members D E (fun b => (df b).trans (dh b).symm)
    subst E
    have fe := ff.ext_l Z.1 fh (fun b bd => by
      obtain_dep ⟨a,ha,ba⟩ := ff.2.1 b bd
      obtain_dep ⟨c,hc,bc⟩ := fh.2.1 b bd
      obtain_dep ⟨x,_,ax⟩ := ei.1.2.2 a ha
      obtain_dep ⟨y,_,cy⟩ := ei.1.2.2 c hc
      have bb := ((df b).mp bd).1
      have bx := (read b x).mpr ⟨bb,Or.inl ⟨a,ba,ax⟩⟩
      have by₀ := (read' b y).mpr ⟨bb,Or.inl ⟨c,bc,cy⟩⟩
      have xy := (fn0_function_l kp gf).1.2 b x y bx by₀
      exact ⟨a,ba,(ei.2 a c y (xy ▸ ax) cy).symm ▸ bc⟩)
    exact kpair_unique_l M Z.1 (fe ▸ p) p'
  have le := ZF.power_function_bound_l I Z hw kinf small pow space
  obtain_dep ⟨h,hi⟩ := le
  obtain_dep ⟨k,ki⟩ := card.2.symm Z I
  have fμ := ZF.exists_compositionInjection Z I hi ki.1
  obtain_dep ⟨m, hm⟩ := ZF.infinite_product_l I Z hw inf inf.2 fμ prod
  exact ZF.exists_compositionInjection Z I inj hm

private set_predicate It_partial_code_d / it_partial_code_m (B P e o f g) in M using Z.1 :=
  ⟪Fn0_d(B,P,g) ∧ (∀ b x, rd_entry0_sat_l(b,x,g) ↔ b ∈ B ∧ It_vpad_d(e,f,o,b,x))⟫

/-- 任意集合的局部函数只需一个幂集值代码。用 γ 的编码标记缺省位，
    因而即使两个定义域不同也能从补全图读回原函数。 -/
theoremₛ it_partial_function_size_l {ω γ A B κ P μ η}
    (hw gη) (limit : M.IsLimitOrdinal η)
    (kinf pow card har small)
    (domain : ∀ f, M.mem f A → ∃ D, M.MemberSubset D B ∧ Fn0_d D γ f) :
    M.CardinalLessOrEqual I A μ := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨β,oβ,gb⟩ := KP.ordinal_successor_l kp (har.1.mem gη)
  obtain_dep ⟨δ,δη,gδ⟩ := limit.2.2 γ gη
  have βη := ordinal_down_l kp oβ har.1 (b := δ) (fun x hx => ((gb x).mp hx).elim
    ((har.1.mem δη).transitive γ gδ x) (fun eq => (Z.1.eq_of_same_members x γ eq).symm ▸ gδ)) δη
  obtain_dep ⟨a,ai⟩ := (har.2 β oβ).mp βη
  obtain_dep ⟨b,bi⟩ := card.2
  letₛ e := ⟪b ∘ a⟫ via ai, bi.1 with ef, ee
  have ei := it_comp_inj_l Z ef ee ai bi.1
  obtain_dep ⟨o,oP,go⟩ := ei.1.2.2 γ gb.predecessor_mem
  have sub : M.MemberSubset γ β := fun x hx => (gb x).mpr (.inl hx)
  letₛ K := ⟪B ⟶ P⟫ using I with space
  letₛ (via [domain, it_vpad_l Z (B := B) ei sub oP, space, fn0_function_l kp]) t :=
    ⟪f ∈ A ↦ g ∈ K | It_partial_code_d(B, P, e, o, f, g)⟫ using I with fn', edge
  case unique =>
    intro f _ g h fg fh
    obtain_dep ⟨gf,rg⟩ := fg
    obtain_dep ⟨hf,rh⟩ := fh
    exact gf.ext_l Z.1 hf (fun b hb => by
      obtain_dep ⟨x,_,bx⟩ := gf.2.1 b hb
      exact ⟨x,bx,(rh b x).mpr ((rg b x).mp bx)⟩)
  have ti : M.IsSetInjectionFromTo I t A K := by
    refine ⟨fn', ?_⟩
    intro f h g e₁ e₂
    obtain ⟨hf, fg⟩ := (edge f g).mp e₁
    obtain ⟨hh, hg⟩ := (edge h g).mp e₂
    obtain_dep ⟨D,dB,ff⟩ := domain f hf
    obtain_dep ⟨C,cB,fh⟩ := domain h hh
    obtain_dep ⟨_,rf⟩ := fg
    obtain_dep ⟨_,rh⟩ := hg
    have pull {f h : M.Domain} (r : ∀ b x, Rd_entry_d b x g ↔ M.mem b B ∧ It_vpad_d e f o b x)
        (s : ∀ b x, Rd_entry_d b x g ↔ M.mem b B ∧ It_vpad_d e h o b x)
        {D : M.Domain} (dB : M.MemberSubset D B) (fn : Fn0_d D γ f) :
        ∀ b x, Rd_entry_d b x f → Rd_entry_d b x h := by
      intro b x bx
      obtain_dep ⟨y,_,xy⟩ := ei.1.2.2 x (sub x (fn.bound_l bx).2)
      have by₀ := (r b y).mpr ⟨dB b (fn.bound_l bx).1,.inl ⟨x,bx,xy⟩⟩
      rcases ((s b y).mp by₀).2 with ⟨z,bz,zy⟩ | ⟨_,yo⟩
      · exact (ei.2 x z y xy zy).symm ▸ bz
      · exact (KP.mem_irrefl_d kp γ ((ei.2 x γ o (yo ▸ xy) go) ▸ (fn.bound_l bx).2)).elim
    exact (fn0_function_l kp ff).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l kp fh).1.1
      (fun b x => ⟨pull rf rh dB ff b x, pull rh rf cB fh b x⟩)
  obtain_dep ⟨u,ui⟩ := ZF.power_function_bound_l I Z hw kinf small pow space
  obtain_dep ⟨v,vi⟩ := card.2.symm Z I
  letₛ w := ⟪u ∘ t⟫ via ti, ui with wf, we
  have wi := it_comp_inj_l Z wf we ti ui
  exact ZF.exists_compositionInjection Z I wi vi.1

/-- 载体与关系只占有限层。秩的值域是一个由载体满射到的序数，故其高度
    严格低于根的 Hartogs 界，秩函数也属于同一个根秩段。 -/
theoremₛ it_vector_rank_mem_l (CM) {ω T γ B κ P μ η W}
    (hw) (tree : It_order_d ω T) (branches : ∀ b, M.mem b B ↔ It_branch_d ω T b)
    (kinf pow inf card har)
    (reg : M.IsRegularCardinal I η) (rank : V_d I η W)
    (wW : M.mem ω W) (bW : M.mem B W) (gη small) :
    ∃ C R θ F, M.mem C W ∧ M.mem R W ∧ M.mem θ W ∧ M.mem F W ∧
      (∀ u, M.mem u C ↔ It_vector_d ω γ B u) ∧
      (∀ u v, Rd_entry_d u v R ↔ M.mem u C ∧ M.mem v C ∧ It_vector_lt_d T B u v) ∧
      M.IsOrdinal θ ∧ Fn0_d C θ F ∧
      ∀ u v a b, Rd_entry_d u v R → Rd_entry_d u a F → Rd_entry_d v b F → M.mem a b := by
  have lim := reg.isLimitOrdinal
  have og := har.1.mem gη
  have gW := ZF.v_ordinal_mem_l I Z rank gη
  obtain_dep ⟨C,R,θ,F,cs,rc,rs,_,ord,fn,onto,exactRank⟩ :=
    it_branch_vector_rank_l Z hw tree (ZFC.dc_l I CM hw) branches
  obtain_dep ⟨Y,yW,bY,gY⟩ := v_joint_bound_l I rank bW gW
  obtain_dep ⟨Q,qW,cover⟩ := v_relation_cover_l I rank lim yW
  obtain_dep ⟨U,uW,wU,qU⟩ := v_joint_bound_l I rank wW qW
  have cW := v_relation_mem_l I rank lim uW (F := C) (fun u hu => by
    obtain_dep ⟨i,f,D,p,hi,ff,dom⟩ := (cs u).mp hu
    have fQ := cover f (fun p hp => by
      obtain_dep ⟨b,hb,a,ha,p⟩ := ff.1 p hp
      exact ⟨b,bY b ((dom b).mp hb).1,a,gY a ha,p⟩)
    exact ⟨i,wU i hi,f,qU f fQ,p⟩)
  have rW := v_relation_mem_l I rank lim cW (F := R) (fun p hp => by
    obtain_dep ⟨x,y,xy⟩ := rc.1 p hp
    obtain_dep ⟨hx,hy⟩ := rc.2 x y ⟨p,xy,hp⟩
    exact ⟨x,hx,y,hy,xy⟩)
  have size := it_vector_size_l Z hw og gη kinf pow inf card har small cs
  obtain_dep ⟨s,si⟩ := ZFC.surjection_bound_l I CM fn onto
  obtain_dep ⟨t,ti⟩ := size
  have θη := (har.2 θ ord).mpr (ZF.exists_compositionInjection Z I si ti)
  have tW := ZF.v_ordinal_mem_l I Z rank θη
  obtain_dep ⟨A,aW,cA,tA⟩ := v_joint_bound_l I rank cW tW
  have fW := v_relation_mem_l I rank lim aW (F := F) (fun p hp => by
    obtain_dep ⟨x,y,xy⟩ := fn.1.1 p hp
    exact ⟨x,cA x (fn.input_mem_of_pairMember ⟨p,xy,hp⟩),
      y,tA y (fn.output_mem_of_pairMember ⟨p,xy,hp⟩),xy⟩)
  exact_pack ⟨C,R,θ,F,cW,rW,tW,fW,cs,rs,ord,fn0_of_function_l (ZF.modelsKP Z) fn,
    fun u v a b uv ua vb => ((exactRank.2.2 v b vb).2 a).mpr
      ⟨u,a,(fn.input_mem_of_pairMember ua),uv,ua,Or.inl rfl⟩⟩

end

end YesMetaZFC.SetTheory.LargeCardinal
