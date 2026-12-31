import YesMetaZFC.Model.SetTheory.Multiverse.PairIdeal

/-! # 非标准自然数序中的无限间隔

用外部递增列定义间隔宽度。证明一个内部自然数长度的递增见证足以
联结标准段与非标准段，并通过溢出一次同时给出左右两个无限间隔。
-/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u

variable {N : Structure.{u}} (I : kpair_convention_l.Interpretation N)
  (Z : N.Models ZF) {ν x y z m : N.Domain} (w : N.IsOmega ν)

include I Z in
/-- 内部表 T 在前 k 个标准下标上精确表示 f。 -/
theoremₛ finite_rows_l (f : Nat → N.Domain) (k : Nat) :
    ∃ T, ∀ i, i < k → ∀ n, Num_d i n → ∀ y, N.PairMember I n y T ↔ y = f i := by
  obtain ⟨a,num⟩ := Classical.axiomOfChoice (num_exists_l (ZF.modelsKP Z))
  obtain ⟨p,code⟩ := Classical.axiomOfChoice fun i => I.total (a i) (f i)
  obtain ⟨T,rows⟩ := finite_code_l Z (fun _ => True) p k
  refine ⟨T,fun i l n ni y => ?_⟩
  have e := num_unique_l Z.1 ni (num i)
  subst n
  constructor
  · rintro ⟨t,c,v⟩
    obtain ⟨j,_,_,rfl⟩ := (rows _).mp v
    obtain ⟨eq,g⟩ := I.injective c (code j)
    have ij := num_injective_l (ZF.modelsKP Z) (eq ▸ num i : Num_d i (a j)) (num j)
    exact ij ▸ g
  · rintro rfl
    exact ⟨p i,code i,(rows _).mpr ⟨i,l,trivial,rfl⟩⟩

/-- 内部长度 m 的递增见证。允许使用只在所需各行有唯一读数的关系。 -/
set_predicate Reach_d / reach_m (x y m) in N using I :=
  ⟪x ∈ y ∧ ∃ T, ∀ i ∈ m, ∃ b ∈ y, x ∈ b ∧ Formula.satisfies_orderedPairMem_iff(i,b,T) ∧
    ∀ j ∈ i, ∀ a, Formula.satisfies_orderedPairMem_iff(j,a,T) → a ∈ b⟫

defₛ Wide_l (N : Structure.{u}) (x y : N.Domain) : Prop :=
  N.mem x y ∧ ∃ f : Nat → N.Domain, (∀ n, N.mem x (f n) ∧ N.mem (f n) y) ∧
    ∀ i j, i < j → N.mem (f i) (f j)

include Z in
theoremₛ reach_finite_l {k : Nat} (mk : Num_d k m) (xy : N.mem x y)
    (f : Nat → N.Domain) (between : ∀ i, i < k → N.mem x (f i) ∧ N.mem (f i) y)
    (rise : ∀ i j, i < j → j < k → N.mem (f i) (f j)) : Reach_d I x y m := by
  obtain ⟨T,rows⟩ := finite_rows_l I Z f k
  refine ⟨xy,T,?_⟩
  intro j jm
  obtain ⟨b,nb⟩ := (num_members_l Z.1 mk).mp jm
  obtain ⟨p,q⟩ := between b.val b.isLt
  refine ⟨f b.val,q,p,(rows _ b.isLt _ nb _).mpr rfl,?_⟩
  intro i ij a h
  obtain ⟨d,nd⟩ := (num_members_l Z.1 nb).mp ij
  have l := Nat.lt_trans d.isLt b.isLt
  rw [(rows _ l _ nd _).mp h]
  exact rise _ _ d.isLt b.isLt

include Z in
theoremₛ Wide_l.reach_l (p : Wide_l N x y) {k} (mk : Num_d k m) : Reach_d I x y m := by
  obtain ⟨xy,f,b,h⟩ := p
  exact reach_finite_l I Z mk xy f (fun _ _ => b _) (fun _ _ l _ => h _ _ l)

include Z w in
theoremₛ Reach_d.wide_l (mw : N.mem m ν) (ms : ¬ Std_d m) (p : Reach_d I x y m) :
    Wide_l N x y := by
  obtain ⟨xy,T,rows⟩ := p
  let kp := ZF.modelsKP Z
  obtain ⟨a,num⟩ := Classical.axiomOfChoice (num_exists_l kp)
  obtain ⟨f,h⟩ := Classical.axiomOfChoice fun i =>
    rows (a i) (ns_above_l kp w mw ms ⟨i,num i⟩)
  exact ⟨xy,f,fun n => ⟨(h n).2.1,(h n).1⟩,
    fun i j l => (h j).2.2.2 _ (num_lt_l Z.1 (num i) (num j) l) _ (h i).2.2.1⟩

include Z w in
theoremₛ Wide_l.split_l (ns : ¬ Omega_std_d ν) (p : Wide_l N x y) :
    ∃ b, Wide_l N x b ∧ Wide_l N b y := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨_,f,inside,inc⟩ := p
  letₛ D := ⟪m ∈ ν | ∃ b, Reach_d(x,b,m) ∧ Reach_d(b,y,m)⟫ using I
  have ok m (nm : Std_d m) : N.mem m D := by
    obtain ⟨k,mk⟩ := nm
    apply (hD _).mpr
    refine ⟨num_mem_l Z.1 w mk,f k,?_,?_⟩
    · exact reach_finite_l I Z mk (inside k).1 f (fun i l => ⟨(inside i).1,inc _ _ l⟩)
        (fun i j l _ => inc i j l)
    · exact reach_finite_l I Z mk (inside k).2 (fun n => f (k+1+n))
        (fun n _ => ⟨inc _ _ (by omega),(inside _).2⟩) (fun i j l _ => inc _ _ (by omega))
  obtain ⟨m,u,s⟩ := std_overspill_l Z.1 w ns ok
  obtain ⟨mw,b,l,r⟩ := (hD _).mp u
  exact ⟨b,l.wide_l I Z w mw s,r.wide_l I Z w mw s⟩

include Z w in
theoremₛ Wide_l.extend_l (zw : N.mem z ν) (lt : N.mem y z) (p : Wide_l N x y) : Wide_l N x z := by
  obtain ⟨xy,f,v,inc⟩ := p
  have tr := ((w.isOrdinal (ZF.modelsKP Z)).mem zw).transitive
  exact ⟨tr y lt x xy,f,fun i => ⟨(v i).1,tr y lt _ (v i).2⟩,inc⟩

include Z w in
theoremₛ Wide_l.avoid_l (ns : ¬ Omega_std_d ν) (yw : N.mem y ν)
    (p : Wide_l N x y) (L : List N.Domain) :
    ∃ b, Wide_l N x b ∧ Wide_l N b y ∧ b ∉ L := by
  induction L generalizing y with
  | nil =>
    obtain ⟨b,l,r⟩ := p.split_l Z w ns
    exact ⟨b,l,r,List.not_mem_nil⟩
  | cons a L ih =>
    obtain ⟨b,l,r,miss⟩ := ih yw p
    by_cases eq : b = a
    · subst a
      obtain ⟨d,m,n,t⟩ := ih (w.transitive (ZF.modelsKP Z) _ yw _ r.1) l
      have ne : d ≠ b := fun e => KP.mem_irrefl_d (ZF.modelsKP Z) _ (e ▸ n.1 : N.mem b b)
      exact ⟨d,m,n.extend_l Z w yw r.1,fun z => (List.mem_cons.mp z).elim ne t⟩
    · exact ⟨b,l,r,fun z => (List.mem_cons.mp z).elim eq miss⟩

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
