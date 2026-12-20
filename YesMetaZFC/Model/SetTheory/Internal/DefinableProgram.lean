import YesMetaZFC.Model.SetTheory.Internal.FunctionCode

/-! # 在给定内部程序上继续编译

保留原程序的两个输入槽 i,j。新公式可在任意多处调用原根行，实参用两次
局部赋值传入。编译只追加指令，原程序的长度不必是外部标准自然数。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}

/-- 内部公式及其两处输入。参数化编译始终在同一个集合结构、同一个赋值空间上进行。 -/
structure Idf_base_m (I : 𝒞.Interpretation M) where
  ω : M.Domain
  X : M.Domain
  R : M.Domain
  E : M.Domain
  n : M.Domain
  F : M.Domain
  t : M.Domain
  i : M.Domain
  j : M.Domain
  omega : M.IsOmega ω
  space : M.IsFunctionSpace I E ω X
  program : Sfm_d I ω n F
  root : M.mem t n
  left : M.mem i ω
  right : M.mem j ω
  diff : i ≠ j

namespace Idf_base_m
variable (b : Idf_base_m I) {d : Nat}

/-- 上界 s 及调用者的槽位。允许重复传入同一实参。 -/
def slots (s : M.Domain) (v : Fin d → M.Domain) : Prop :=
  M.mem s b.ω ∧ M.mem b.i s ∧ M.mem b.j s ∧
    ∀ l, M.mem (v l) s ∧ v l ≠ b.i ∧ v l ≠ b.j

/-- 原根行在指定的两个输入处判定关系 P，其他坐标允许任意赋值。 -/
def reads (P : M.Domain → M.Domain → Prop) : Prop :=
  ∀ f, M.mem f b.E → ∀ x y, M.PairMember I b.i x f → M.PairMember I b.j y f →
    (Ssat_d I b.X b.R b.E b.F b.n b.t f ↔ P x y)

/-- 在保留原根行的任意合法前缀之后，可将给定关系编为一行。 -/
def defines (P : (Fin d → M.Domain) → Prop) : Prop :=
  ∀ ⦃m G⦄, Sbuild_d I b.ω b.n b.F m G b.t →
    ∀ ⦃s v⦄, b.slots s v → ∃ l H r, Sbuild_d I b.ω m G l H r ∧
      ∀ f, M.mem f b.E → ∀ x : Fin d → M.Domain, (∀ i, M.PairMember I (v i) (x i) f) →
        (Ssat_d I b.X b.R b.E H l r f ↔ P x)

theoremₛ start_l : Sbuild_d I b.ω b.n b.F b.n b.F b.t := by
  have seq := b.program.2.1
  exact ⟨b.program,⟨seq.2.1.1,fun i x => ⟨fun h => ⟨(seq.2.2 i).mpr ⟨x,h⟩,h⟩,And.right⟩⟩,
    fun _ h => h,b.root⟩

theoremₛ keep_l {l G m H r} (h : Sbuild_d I b.ω b.n b.F l G b.t)
    (g : Sbuild_d I b.ω l G m H r) : Sbuild_d I b.ω b.n b.F m H b.t :=
  {h.comp I g with root := g.span _ h.root}

variable {b} {P Q : (Fin d → M.Domain) → Prop}

theoremₛ defines.congr_l (h : b.defines P)
    (eq : ∀ x, (∀ i, M.mem (x i) b.X) → (P x ↔ Q x)) : b.defines Q := by
  intro m G old s v ok
  obtain_dep ⟨l,H,r,add,read⟩ := h old ok
  exact ⟨l,H,r,add,fun f hf x hx => (read f hf x hx).trans
    (eq x (fun i => ((b.space f).mp hf).output_mem_of_pairMember (hx i)))⟩

theoremₛ defines.rename_l {e} (h) (u : Fin d → Fin e) :
    b.defines (fun x => P (fun i => x (u i))) := by
  intro m G old s v ok
  have ok' : b.slots s (fun i => v (u i)) :=
    ⟨ok.1,ok.2.1,ok.2.2.1,fun i => ok.2.2.2 (u i)⟩
  obtain_dep ⟨l,H,r,add,read⟩ := h old ok'
  exact ⟨l,H,r,add,fun f hf x hx => read f hf _ (fun i => hx (u i))⟩

variable (Z : M.Models ZF)
include Z

theoremₛ defines.neg_l (h) : b.defines (fun x => ¬ P x) := by
  intro m G old s v ok
  obtain_dep ⟨l,H,r,add,read⟩ := h old ok
  obtain_dep ⟨a,A,t,step,sat⟩ := sfm_neg_l I Z b.omega add.program add.root
  exact ⟨a,A,t,add.comp I step,fun f hf x hx =>
    (sat _ _ _ f hf).trans (not_congr (read f hf x hx))⟩

theoremₛ defines.and_l (h) (g : b.defines Q) : b.defines (fun x => P x ∧ Q x) := by
  intro m G old s v ok
  obtain_dep ⟨l,H,r,add,read⟩ := h old ok
  obtain_dep ⟨a,A,t,add',read'⟩ := g (b.keep_l old add) ok
  obtain_dep ⟨n,B,u,step,sat⟩ := sfm_and_l I Z b.omega add'.program (add'.span _ add.root) add'.root
  refine ⟨n,B,u,(add.comp I add').comp I step,fun f hf x hx => ?_⟩
  exact (sat _ _ _ f hf).trans (and_congr
    ((add'.sat_l I Z add.program add.root _ _ _ f).symm.trans (read f hf x hx)) (read' f hf x hx))

theoremₛ defines.or_l (h g) : b.defines (fun x => P x ∨ Q x) :=
  (((h.neg_l Z).and_l Z (g.neg_l Z)).neg_l Z).congr_l fun _ _ => by
    classical
    simp only [← not_or,Classical.not_not]

theoremₛ defines.imp_l (h g) : b.defines (fun x => P x → Q x) :=
  ((h.and_l Z (g.neg_l Z)).neg_l Z).congr_l fun _ _ => by
    classical
    simp only [not_and,Classical.not_not]

theoremₛ defines.iff_l (h g) : b.defines (fun x => P x ↔ Q x) :=
  ((h.imp_l Z g).and_l Z (g.imp_l Z h)).congr_l fun _ _ => iff_iff_implies_and_implies.symm

/-- 新槽取现有上界 s，再将上界推进一步。 -/
theoremₛ defines.ex_l {H : (Fin (d+1) → M.Domain) → Prop} (body : b.defines H) :
    b.defines (fun x : Fin d → M.Domain => ∃ y, M.mem y b.X ∧ H (Fin.cases y x)) := by
  intro m G old s v ok
  obtain_dep ⟨t,st,tw⟩ := b.omega.1.2 s ok.1
  have up i hi := (st i).mpr (.inl hi)
  have ne {i} (hi : M.mem i s) : i ≠ s := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) s (eq ▸ hi)
  have more : b.slots t (Fin.cases s v) :=
    ⟨tw,up _ ok.2.1,up _ ok.2.2.1,Fin.cases
      ⟨st.predecessor_mem,(ne ok.2.1).symm,(ne ok.2.2.1).symm⟩
      (fun i => ⟨up _ (ok.2.2.2 i).1,(ok.2.2.2 i).2⟩)⟩
  obtain_dep ⟨l,L,r,add,read⟩ := body old more
  obtain_dep ⟨n,B,u,step,sat⟩ := sfm_ex_l I Z b.omega add.program ok.1 add.root
  refine ⟨n,B,u,add.comp I step,fun f hf x hx => (sat _ _ _ f hf).trans ?_⟩
  have row y g (hy : Senv_update_d I f s y g) :
      ∀ i, M.PairMember I (Fin.cases s v i) (Fin.cases y x i) g :=
    Fin.cases ((hy.2 s y).mpr (.inl ⟨rfl,rfl⟩))
      (fun i => (hy.2 _ _).mpr (.inr ⟨ne (ok.2.2.2 i).1,hx i⟩))
  have ff := (b.space f).mp hf
  constructor
  · rintro ⟨y,g,yy,hy,true'⟩
    exact ⟨y,yy,(read g ((b.space g).mpr (hy.function_l I ff ok.1 yy)) _ (row y g hy)).mp true'⟩
  · rintro ⟨y,yy,val⟩
    obtain_dep ⟨g,hy,gg⟩ := senv_update_exists_l I Z ff ok.1 yy
    exact ⟨y,g,yy,hy,(read g ((b.space g).mpr gg) _ (row y g hy)).mpr val⟩

theoremₛ defines.all_l {H} (body) :
    b.defines (fun x : Fin d → M.Domain => ∀ y, M.mem y b.X → H (Fin.cases y x)) :=
  ((body.neg_l Z).ex_l Z).neg_l Z |>.congr_l fun x _ => by
    classical
    simp only [not_exists,not_and,Classical.not_not]

/-- 将坐标 p 的值传入旧根行的槽 u。等号只约束一次局部更新，
因此旧程序的任意内部长度和先前量词都无需改写。 -/
private theoremₛ load_l (b : Idf_base_m I) {n F t u p}
    (hf : Sfm_d I b.ω n F) (ht : M.mem t n) (hu : M.mem u b.ω)
    (hp : M.mem p b.ω) (ne : p ≠ u) :
    ∃ l H r, Sbuild_d I b.ω n F l H r ∧
      ∀ f, M.mem f b.E → ∀ x, M.PairMember I p x f →
        (Ssat_d I b.X b.R b.E H l r f ↔ ∃ g, Senv_update_d I f u x g ∧ Ssat_d I b.X b.R b.E F n t g) := by
  obtain_dep ⟨a,A,eq,read⟩ := sfm_eq_l I Z b.omega hf hu hp
  obtain_dep ⟨c,C,v,both,check⟩ := sfm_and_l I Z b.omega eq.program eq.root (eq.span _ ht)
  obtain_dep ⟨l,H,r,step,ex⟩ := sfm_ex_l I Z b.omega both.program hu both.root
  refine ⟨l,H,r,(eq.comp I both).comp I step,fun f fe x px => (ex _ _ _ f fe).trans ?_⟩
  have fn := (b.space f).mp fe
  have test {y g} (yx : M.mem y b.X) (upd : Senv_update_d I f u y g) :
      Ssat_d I b.X b.R b.E C c v g ↔ y = x ∧ Ssat_d I b.X b.R b.E F n t g := by
    have ge := (b.space g).mpr (upd.function_l I fn hu yx)
    exact (check _ _ _ g ge).trans (and_congr
      (read _ _ _ g y x b.space ge ((upd.2 _ _).mpr (.inl ⟨rfl,rfl⟩)) ((upd.2 _ _).mpr (.inr ⟨ne,px⟩)))
      (eq.sat_l I Z hf ht _ _ _ g).symm)
  constructor
  · rintro ⟨y,g,yx,upd,h⟩
    obtain ⟨rfl,tg⟩ := (test yx upd).mp h
    exact ⟨g,upd,tg⟩
  · rintro ⟨g,upd,tg⟩
    have xx := fn.output_mem_of_pairMember px
    exact ⟨x,g,xx,upd,(test xx upd).mpr ⟨rfl,tg⟩⟩

/-- 两个实参可以相同。外层的槽位与被调用程序的 i,j 分离。 -/
theoremₛ reads.call_l {D} (read : b.reads D) (p q : Fin d) :
    b.defines (fun x => D (x p) (x q)) := by
  intro n F old s v ok
  have vw l := (b.omega.isOrdinal (ZF.modelsKP Z)).transitive s ok.1 _ (ok.2.2.2 l).1
  obtain_dep ⟨a,A,r,first,arg⟩ := b.load_l Z old.program old.root b.right (vw q) (ok.2.2.2 q).2.2
  obtain_dep ⟨c,C,t,second,call⟩ := b.load_l Z first.program first.root b.left (vw p) (ok.2.2.2 p).2.1
  refine ⟨c,C,t,first.comp I second,fun f fe x hx => (call f fe _ (hx p)).trans ?_⟩
  have fn := (b.space f).mp fe
  have xx l := fn.output_mem_of_pairMember (hx l)
  have step {g} (fg : Senv_update_d I f b.i (x p) g) :
      Ssat_d I b.X b.R b.E A a r g ↔ D (x p) (x q) := by
    have gn := fg.function_l I fn b.left (xx p)
    have ix := (fg.2 b.i (x p)).mpr (.inl ⟨rfl,rfl⟩)
    have qx := (fg.2 _ _).mpr (.inr ⟨(ok.2.2.2 q).2.1,hx q⟩)
    refine (arg g ((b.space g).mpr gn) _ qx).trans ?_
    have final {h} (gh : Senv_update_d I g b.j (x q) h) :
        Ssat_d I b.X b.R b.E F n b.t h ↔ D (x p) (x q) := by
      have he := (b.space h).mpr (gh.function_l I gn b.right (xx q))
      exact (old.sat_l I Z b.program b.root _ _ _ h).symm.trans
        (read h he _ _ ((gh.2 _ _).mpr (.inr ⟨b.diff,ix⟩)) ((gh.2 _ _).mpr (.inl ⟨rfl,rfl⟩)))
    refine ⟨fun ⟨_,gh,h⟩ => (final gh).mp h,fun h => ?_⟩
    obtain_dep ⟨z,gz,_⟩ := senv_update_exists_l I Z gn b.right (xx q)
    exact ⟨z,gz,(final gz).mpr h⟩
  refine ⟨fun ⟨_,fg,h⟩ => (step fg).mp h,fun h => ?_⟩
  obtain_dep ⟨g,fg,_⟩ := senv_update_exists_l I Z fn b.left (xx p)
  exact ⟨g,fg,(step fg).mpr h⟩

end Idf_base_m
end YesMetaZFC.SetTheory.Internal
