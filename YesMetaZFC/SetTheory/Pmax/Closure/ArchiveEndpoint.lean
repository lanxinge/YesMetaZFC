import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveSteps

/-! # 末行的全部旧腿及其实际满覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 末腿的一端已经坍塌，另一端使用实际原始末行。图精确保留原档案的求值。 -/
structure Cl_terminal_leg_d {W R : M.Domain} (ne : ∃ x, M.mem x W)
    (e A C : M.Domain) (f : (smdl_structure_l I (R := R) ne).Domain) (g : M.Domain) : Prop where
  fn : M.IsSetFunctionFromTo I g A C
  read : ∀ x y, Rd_entry_d x y g ↔ M.mem x A ∧ ∃ hy : M.mem y W,
    ∃ a : (smdl_structure_l I (R := R) ne).Domain, Rd_entry_d a.val x e ∧ Rd_entry_d a ⟨y,hy⟩ f
  atoms : ∀ x u y v, Rd_entry_d x y g → Rd_entry_d u v g →
    (x = u ↔ y = v) ∧ (M.mem x u ↔ Rd_entry_d y v R)

/-- 解码严格早期域到实际末行的箭头。只在源侧应用坍塌，末行无须整体良基。 -/
theorem Cl_prefix_scope_d.terminal_leg_l {W R B D V e A C : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D V e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (cert : Co_strength_check0_d w)
    (carrier : ∀ y, M.mem y C ↔ M.mem y W ∧ Rd_entry_d y (w 12).val R)
    {i c X S f : (smdl_structure_l I (R := R) ne).Domain}
    (ic : Rd_entry_d i c (w 3)) (src : Co_member0_d c X S)
    (leg : It_map0_d (w 4) i (w 10) f)
    (xa : Rd_entry_d X.val A e) :
    ∃ g, Cl_terminal_leg_d Z ne e A C f g := by
  let N := smdl_structure_l I (R := R) ne
  have dst : Co_member0_d (w 11) (w 12) (w 13) := cert.2.2.2.2.1
  have last : Rd_entry_d (w 10) (w 11) (w 3) := cert.2.2.2.1
  obtain_dep ⟨fn,atoms⟩ := cl_archive_arrow_l kp cert.1 ic src last dst leg
  have hfn := fn0_function_l kp fn
  let t : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have closed : t.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  let vs : Fin 3 → Term 9 := fun j => [.newest,.bound 1,.bound 7].get j
  let φ : BinarySchema 6 := {
    code := closedₛ[⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      rr_rel_closed_l kpair_convention_l t closed _ _ _ rfl rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))⟩⟩⟩] .conj (.mem .newest (.bound 7)) (Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
        (rr_rel_m kpair_convention_l t (.bound 5) (.bound 6) vs))) }
  let ρ : Env M 6 := ⟨fun j => [D,e,W,R,f.val,C].get j,fun _ => D⟩
  have read x y : φ.denote ρ x y ↔ ∃ hy : M.mem y C,
      ∃ a : N.Domain, Rd_entry_d a.val x e ∧ Rd_entry_d a ⟨y,((carrier y).mp hy).1⟩ f := by
    have sat (hy : M.mem y C) (a : N.Domain) :
        Formula.satisfies (((ρ.push x).push y).push a.val)
          (rr_rel_m kpair_convention_l t (.bound 5) (.bound 6) vs) ↔
        Rd_entry_d a (⟨y,((carrier y).mp hy).1⟩ : N.Domain) f := by
      let η : Env N 3 := ⟨fun i => [a,⟨y,((carrier y).mp hy).1⟩,f].get i,fun _ => a⟩
      exact (rr_rel_sat_l I ne t closed η (((ρ.push x).push y).push a.val) (.bound 5) (.bound 6) vs
        rfl rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))).trans
          (rd_entry0_sat_l kp.1 η (.bound 0) (.bound 1) (.bound 2))
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    change (M.mem y C ∧ ∃ a, M.mem a D ∧ Rd_entry_d a x e ∧ Formula.satisfies
      (((ρ.push x).push y).push a) (rr_rel_m kpair_convention_l t (.bound 5) (.bound 6) vs)) ↔ _
    constructor
    · rintro ⟨hy,a,ad,ax,h⟩
      let b : N.Domain := ⟨a,scope.initial.1 a ad⟩
      exact ⟨hy,b,ax,(sat hy b).mp h⟩
    · rintro ⟨hy,a,ax,fxy⟩
      exact ⟨hy,a.val,(scope.iso.function.bound_l ax).1,ax,(sat hy a).mpr fxy⟩
  have names := cl_collapse_members_l Z ne scope.initial scope.iso xa
  obtain_dep ⟨g,gg,tab⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := A) (target := C)
    (fun x hx => by
      obtain_dep ⟨a,ax,ea⟩ := (names x).mp hx
      obtain_dep ⟨b,hb,ab⟩ := fn.2.1 a ax
      have bc := (carrier b.val).mpr ⟨b.property,hb⟩
      exact ⟨b.val,(read x b.val).mpr ⟨bc,a,ea,ab⟩⟩)
    (fun x _ y z hy hz => by
      obtain_dep ⟨_,a,ax,ay⟩ := (read x y).mp hy
      obtain_dep ⟨_,b,bx,bz⟩ := (read x z).mp hz
      have same : a = b := Subtype.ext ((scope.iso.bijection_l K).1.2 a.val b.val x ax bx)
      exact congrArg (fun t : N.Domain => t.val) (hfn.1.2 _ _ _ ay (same.symm ▸ bz)))
    (fun x y _ h => ((read x y).mp h).1)
  have row x y : Rd_entry_d x y g ↔ M.mem x A ∧ ∃ hy : M.mem y W,
      ∃ a : N.Domain, Rd_entry_d a.val x e ∧ Rd_entry_d a ⟨y,hy⟩ f := by
    apply (tab x y).trans
    apply and_congr_right
    intro _
    refine (read x y).trans ⟨?_,?_⟩
    · rintro ⟨hy,a,ax,ay⟩
      exact ⟨((carrier y).mp hy).1,a,ax,ay⟩
    · rintro ⟨hy,a,ax,ay⟩
      exact ⟨(carrier y).mpr ⟨hy,hfn.output_mem_of_pairMember ay⟩,a,ax,ay⟩
  refine ⟨g,gg,row,?_⟩
  intro x u y v xy uv
  obtain_dep ⟨_,yw,a,ax,ay⟩ := (row x y).mp xy
  obtain_dep ⟨_,vw,b,bu,bv⟩ := (row u v).mp uv
  let y₀ : N.Domain := ⟨y,yw⟩
  let v₀ : N.Domain := ⟨v,vw⟩
  have ab := atoms a (fn.bound_l ay).1 b (fn.bound_l bv).1 y₀ (fn.bound_l ay).2 v₀ (fn.bound_l bv).2 ay bv
  have e₀ : a = b ↔ x = u := ⟨fun h => (fn0_function_l K scope.iso.function).1.2 _ _ _ ax (h.symm ▸ bu),
    fun h => Subtype.ext ((scope.iso.bijection_l K).1.2 _ _ _ (h ▸ ax) bu)⟩
  have e₁ : y₀ = v₀ ↔ y = v := ⟨congrArg (fun t : N.Domain => t.val),fun h => Subtype.ext h⟩
  have rel := scope.iso.member a.val (scope.iso.function.bound_l ax).1 b.val (scope.iso.function.bound_l bu).1
    x (scope.iso.function.bound_l ax).2 u (scope.iso.function.bound_l bu).2 ax bu
  exact ⟨e₀.symm.trans (ab.1.trans e₁),rel.symm.trans ab.2⟩

/-- 每个末行元素均由原表某个严格早期阶段的实际末腿取到。 -/
noncomputable def Cl_terminal_cover_d {W R : M.Domain} (ne : ∃ x, M.mem x W)
    (w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain) (e C : M.Domain) : Prop :=
    ∀ y, M.mem y C →
      ∃ i c X S f : (smdl_structure_l I (R := R) ne).Domain,
        (smdl_structure_l I (R := R) ne).mem i (w 10) ∧ Rd_entry_d i c (w 3) ∧ Co_member0_d c X S ∧
        It_map0_d (w 4) i (w 10) f ∧ ∃ d A T g x, Rd_entry_d c.val d e ∧
          Rd_entry_d X.val A e ∧ Rd_entry_d S.val T e ∧ M.TransitiveSet A ∧ Smem_d I d A T ∧
          Cl_terminal_leg_d Z ne e A C f g ∧ Rd_entry_d x y g

/-- 原极限条目覆盖实际原始末行中的每个元素。每个代表都来自已解码的旧行。 -/
theorem Cl_prefix_scope_d.terminal_cover_l {W R B D V e C : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D V e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (cert : Co_strength_check0_d w)
    (lim : (smdl_structure_l I (R := R) ne).IsLimitOrdinal (w 10))
    (carrier : ∀ y, M.mem y C ↔ M.mem y W ∧ Rd_entry_d y (w 12).val R) : Cl_terminal_cover_d Z ne w e C := by
  let N := smdl_structure_l I (R := R) ne
  intro y hy
  let b : N.Domain := ⟨y,((carrier y).mp hy).1⟩
  have bX : N.mem b (w 12) := ((carrier y).mp hy).2
  have dst : Co_member0_d (w 11) (w 12) (w 13) := cert.2.2.2.2.1
  have last : Rd_entry_d (w 10) (w 11) (w 3) := cert.2.2.2.1
  have ha := (cert.2.1 (w 10)).mpr (.inr fun _ => Iff.rfl)
  obtain_dep ⟨i,hi,f,a,leg,ab⟩ := cert.1.2.2.2.2.2.read_l kp ha lim last
    ((co_member0_iff_l kp).mp dst).2.1 bX
  have ia := (cert.2.1 i).mpr (.inl hi)
  obtain_dep ⟨c,cb,ic⟩ := cert.1.1.2.1.2.1 i ia
  obtain_dep ⟨X,_,S,_,src,_⟩ := cert.1.2.1 i ia c cb ic
  have f₀ := it_map0_iff_l.mpr leg
  obtain_dep ⟨d,A,T,cd,xa,st,tr,sm,read⟩ := scope.chart_read_l Z kp hi ic src
  have aX := (cl_archive_arrow_l kp cert.1 ic src last dst f₀).1.bound_l ab |>.1
  have xd := scope.initial.2 X.val (scope.iso.function.bound_l xa).1 a.val a.property aX
  obtain_dep ⟨x,_,ax⟩ := scope.iso.function.2.1 a.val xd
  obtain_dep ⟨g,gg⟩ := scope.terminal_leg_l Z kp cert carrier ic src f₀ xa
  exact_pack ⟨i,c,X,S,f,hi,ic,src,f₀,d,A,T,g,x,cd,xa,st,tr,sm,gg,
    (gg.read x y).mpr ⟨(read x).mpr ⟨a,aX,ax⟩,b.property,a,ax,ab⟩⟩

/-- 一条已解码的早期箭头与两条真实末腿保持原档案的交换律。 -/
theorem Cl_prefix_scope_d.terminal_comp_l {W R B D V e A C Y g p q : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D V e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (cert : Co_strength_check0_d w)
    {i j c X S d X' S' f f₀ f₁ : (smdl_structure_l I (R := R) ne).Domain}
    (ic : Rd_entry_d i c (w 3)) (src : Co_member0_d c X S)
    (jd : Rd_entry_d j d (w 3)) (mid : Co_member0_d d X' S')
    (ij : It_map0_d (w 4) i j f) (it : It_map0_d (w 4) i (w 10) f₀) (jt : It_map0_d (w 4) j (w 10) f₁)
    (xa : Rd_entry_d X.val A e) (fg : Rd_entry_d f.val g e)
    (left : Cl_terminal_leg_d Z ne e A C f₀ p) (right : Cl_terminal_leg_d Z ne e Y C f₁ q)
    {x y z : M.Domain} (xy : Rd_entry_d x y g) (yz : Rd_entry_d y z q) (xA : M.mem x A) :
    Rd_entry_d x z p := by
  obtain_dep ⟨a,_,ax⟩ := (cl_collapse_members_l Z ne scope.initial scope.iso xa x).mp xA
  obtain_dep ⟨_,zw,b,by₀,bz⟩ := (right.read y z).mp yz
  have ab := (cl_collapse_entry_l Z ne kp.1 scope.initial scope.iso ax by₀ fg).mpr xy
  have last : Rd_entry_d (w 10) (w 11) (w 3) := cert.2.2.2.1
  have dst : Co_member0_d (w 11) (w 12) (w 13) := cert.2.2.2.2.1
  have az := cl_archive_comp_l kp cert.1 ic src jd mid last dst ij jt it ab bz
  exact (left.read x z).mpr ⟨xA,zw,a,ax,az⟩

/-- 任意两个旧代表能进入一个共同早期行。末行的相等与成员关系恰由该行中的两个像判定。 -/
theorem Cl_prefix_scope_d.terminal_join_l {W R B D V e A C Y p q : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D V e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (cert : Co_strength_check0_d w)
    (ord : (smdl_structure_l I (R := R) ne).IsOrdinal (w 10))
    (carrier : ∀ y, M.mem y C ↔ M.mem y W ∧ Rd_entry_d y (w 12).val R)
    {i j c X S d X' S' f₀ f₁ : (smdl_structure_l I (R := R) ne).Domain}
    (hi : (smdl_structure_l I (R := R) ne).mem i (w 10))
    (hj : (smdl_structure_l I (R := R) ne).mem j (w 10))
    (ic : Rd_entry_d i c (w 3)) (src : Co_member0_d c X S)
    (jd : Rd_entry_d j d (w 3)) (dst : Co_member0_d d X' S')
    (it : It_map0_d (w 4) i (w 10) f₀) (jt : It_map0_d (w 4) j (w 10) f₁)
    (xa : Rd_entry_d X.val A e) (yb : Rd_entry_d X'.val Y e)
    (left : Cl_terminal_leg_d Z ne e A C f₀ p) (right : Cl_terminal_leg_d Z ne e Y C f₁ q)
    {x y u v : M.Domain} (xu : Rd_entry_d x u p) (yv : Rd_entry_d y v q) :
    ∃ k cₖ Xₖ Sₖ g₀ g₁ f : (smdl_structure_l I (R := R) ne).Domain,
      (smdl_structure_l I (R := R) ne).mem k (w 10) ∧
      Rd_entry_d k cₖ (w 3) ∧ Co_member0_d cₖ Xₖ Sₖ ∧ It_map0_d (w 4) i k g₀ ∧
      It_map0_d (w 4) j k g₁ ∧ It_map0_d (w 4) k (w 10) f ∧
      ∃ E j₀ j₁ jₜ a b, Rd_entry_d Xₖ.val E e ∧ Rd_entry_d g₀.val j₀ e ∧ Rd_entry_d g₁.val j₁ e ∧
        Cl_terminal_leg_d Z ne e E C f jₜ ∧ Rd_entry_d x a j₀ ∧ Rd_entry_d y b j₁ ∧
        Rd_entry_d a u jₜ ∧ Rd_entry_d b v jₜ ∧ (a = b ↔ u = v) ∧ (M.mem a b ↔ Rd_entry_d u v R) := by
  let N := smdl_structure_l I (R := R) ne
  obtain_dep ⟨k,hk,ik,jk⟩ : ∃ k, N.mem k (w 10) ∧ (i = k ∨ N.mem i k) ∧ (j = k ∨ N.mem j k) := by
    rcases ord.wellOrder.linear.compare i hi j hj with eq | h | h
    · exact ⟨j,hj,.inl (kp.1.eq_of_same_members i j eq),.inl rfl⟩
    · exact ⟨j,hj,.inr h,.inl rfl⟩
    · exact ⟨i,hi,.inl rfl,.inr h⟩
  have ka := (cert.2.1 k).mpr (.inl hk)
  have ta := (cert.2.1 (w 10)).mpr (.inr (fun _ => Iff.rfl))
  obtain_dep ⟨cₖ,cb,kc⟩ := cert.1.1.2.1.2.1 k ka
  obtain_dep ⟨Xₖ,_,Sₖ,_,sm,_⟩ := cert.1.2.1 k ka cₖ cb kc
  obtain ⟨g₀,ig⟩ := cl_archive_leg_l kp cert.1 ka ik
  obtain ⟨g₁,jg⟩ := cl_archive_leg_l kp cert.1 ka jk
  obtain_dep ⟨f,kf⟩ := cl_archive_leg_l kp cert.1 ta (.inr hk)
  obtain_dep ⟨_,E,_,_,xe,_,_,_,_⟩ := scope.chart_read_l Z kp hk kc sm
  obtain_dep ⟨j₀,e₀,h₀,_⟩ := scope.arrow_read_l Z kp cert hi hk ic src kc sm ig xa xe
  obtain_dep ⟨j₁,e₁,h₁,_⟩ := scope.arrow_read_l Z kp cert hj hk jd dst kc sm jg yb xe
  obtain ⟨jₜ,term⟩ := scope.terminal_leg_l Z kp cert carrier kc sm kf xe
  have xA := left.fn.input_mem_of_pairMember xu
  have yY := right.fn.input_mem_of_pairMember yv
  obtain_dep ⟨a,aE,xa₀⟩ := h₀.2.2 x xA
  obtain_dep ⟨b,bE,yb₁⟩ := h₁.2.2 y yY
  obtain_dep ⟨u',_,au'⟩ := term.fn.2.2 a aE
  obtain_dep ⟨v',_,bv'⟩ := term.fn.2.2 b bE
  have xu' := scope.terminal_comp_l Z kp cert ic src kc sm ig it kf xa e₀ left term xa₀ au' xA
  have yv' := scope.terminal_comp_l Z kp cert jd dst kc sm jg jt kf yb e₁ right term yb₁ bv' yY
  have au := left.fn.1.2 x u' u xu' xu ▸ au'
  have bv := right.fn.1.2 y v' v yv' yv ▸ bv'
  exact_pack ⟨k,cₖ,Xₖ,Sₖ,g₀,g₁,f,hk,kc,sm,ig,jg,kf,E,j₀,j₁,jₜ,a,b,xe,e₀,e₁,term,xa₀,yb₁,au,bv,term.atoms a b u v au bv⟩

end YesMetaZFC.SetTheory.Pmax
