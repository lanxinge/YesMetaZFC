import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameDomain
import YesMetaZFC.Model.SetTheory.Internal.QuotientArguments
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateQuotientSubsets

/-! # 低序数本身作为公式实参

固定投影函数 f，只让单点支撑随序数变化。名字是三元组 (1,⟨α⟩,f)。
给定原结构上的二元公式，压扁结构可以直接在同两个序数上判定它。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {W U : M.Domain}

set_predicate Eg_column_d / eg_column_m (n f x p q) in M :=
  ⟪rd_triple0_sat_l(p,n,q,f) ∧ (∀ t ∈ q, ∃ i ∈ n, kpair0_sat_l(t,i,x)) ∧
    ∀ i ∈ n, rd_entry0_sat_l(i,x,q)⟫

private theoremₛ eg_column_delta_l {l₀} (n f x p q : Term l₀) :
    (eg_column_m n f x p q).IsDelta0 :=
  .conj (rd_triple0_delta_l ..) (.conj (.forallMem _ (.existsMem _ (kpair0_delta_l ..)))
    (.forallMem _ (rd_entry0_delta_l ..)))

private theoremₛ Eg_column_d.inject_l {y} (l₀ : M.Models KP) (one : Num_d 1 n)
    (xy : M.mem x y) (col : Eg_column_d n f x p q) : Co_inj0_d n y q := by
  obtain_dep ⟨z,zero,step⟩ := one
  have same i (hi : M.mem i n) : i = z :=
    ((step i).mp hi).elim (fun h => (zero _ h).elim) (l₀.1.eq_of_same_members i z)
  have val {i t} (it : Rd_entry_d i t q) : t = x := by
    obtain_dep ⟨r,tag,rq⟩ := it
    chaseₛ [col.2]
  refine ⟨⟨?_,fun i h => ⟨x,xy,col.2.2 i h⟩,fun _ _ _ _ _ _ h g => (val h).trans (val g).symm⟩,
    fun i hi j hj _ _ _ _ => (same i hi).trans (same j hj).symm⟩
  chaseₛ [col.2]

variable (hs : Spred_d I c W R S)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
variable (tw : M.TransitiveSet W)

include tw in
private theoremₛ eg_column_formula_l (n f : N.Domain) :
    ∃ ψ : BinarySchema 2, ∀ x p : N.Domain,
      ψ.denote (⟨Fin.cases n (fun _ => f),fun _ => f⟩ : Env N 2) x p ↔
        ∃ q, M.mem q W ∧ Eg_column_d n.val f.val x.val p.val q := by
  let body : Formula 1 5 := eg_column_m (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest
  have closed : body.FreeClosed := by simp -implicitDefEqProofs [body]
  let ψ : BinarySchema 2 := { code := closedₛ[pr_base_closed_l body closed] .existsE (pr_base_m body) }
  let ρ : Env N 2 := ⟨Fin.cases n (fun _ => f),fun _ => f⟩
  refine ⟨ψ,fun x p => ?_⟩
  have read (q : N.Domain) :
      Formula.satisfies (((ρ.push x).push p).push q) (pr_base_m body) ↔
        Eg_column_d n.val f.val x.val p.val q.val := by
    apply (pr_base_sat_l I k hs tw _ body (eg_column_delta_l ..)).trans
    exact eg_column_sat_l Z.1 ..
  change ψ.denote ρ x p ↔ _
  simp only [ψ,schema_read,Formula.satisfies_exists_iff,read]
  exact ⟨fun ⟨q,h⟩ => ⟨q.val,q.property,h⟩,fun ⟨q,qw,h⟩ => ⟨⟨q,qw⟩,h⟩⟩

variable (hw : M.IsOmega ω) (ht : Ra_height_d χ W) (cw : Rd_closed_d W)
    (lc : M.IsLimitOrdinal χ) (vw : M.MemberSubset V W) (low : Eg_source_d ω d V)
    (dv : M.mem d V) (vx : M.MemberSubset V X) (dc : M.MemberSubset d C)
    (src : Eg_source_d ω d X) (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (cd : M.MemberSubset χ d')
include tw hw ht cw lc vw low dv vx dc src emb crit cd

theoremₛ eg_ordinal_names_l :
    ∃ (n f : N.Domain) (ψ : BinarySchema 2), ∀ x : N.Domain, M.mem x.val χ →
      (∃ p, ψ.denote (⟨Fin.cases n (fun _ => f),fun _ => f⟩ : Env N 2) x p) ∧
      ∀ p, ψ.denote ⟨Fin.cases n (fun _ => f),fun _ => f⟩ x p →
        Eg_denote_d ω V j d χ C p.val x.val := by
  obtain_dep ⟨n,f,one,nw,fv,⟨D,sp,fn⟩,proj⟩ := crit.projection_l Z hw src emb low dv vx
  have wc := hw.subset_limitOrdinal k lc
  let n' : N.Domain := ⟨n,((ht n).mp (wc n nw)).1⟩
  let f' : N.Domain := ⟨f,vw _ fv⟩
  obtain_dep ⟨ψ,read⟩ := eg_column_formula_l Z hs tw n' f'
  refine ⟨n',f',ψ,fun x xc => ⟨?_,?_⟩⟩
  · obtainₛ q,hq,at' := ⟪n ↦ x.val ∈ χ⟫ using I via xc
    obtain_dep ⟨p,tag⟩ := pc_triple_exists_l k n q f
    have col : Eg_column_d n f x.val p q := by
      refine ⟨tag,?_,fun i hi => (at' i x.val).mpr ⟨hi,rfl⟩⟩
      intro t tq
      obtain_dep ⟨i,y,iy⟩ := hq.1.1 t tq
      obtain ⟨hin,rfl⟩ := (at' i y).mp ⟨t,iy,tq⟩
      exact ⟨i,hin,iy⟩
    have qw := eg_support_mem_l Z hw ht cw nw (col.inject_l k one xc) wc
    have pw := cw .triple n q f n'.property qw f'.property p (rd_triple_value_l Z.1 tag)
    exact ⟨⟨p,pw⟩,(read _ _).mpr ⟨q,qw,col⟩⟩
  · intro p h
    obtain_dep ⟨q,_,col⟩ := (read _ _).mp h
    have inj := col.inject_l k one xc
    exact ⟨n,q,f,col.1,⟨nw,inj,fv,D,sp,fn.mono_target_l dc⟩,
      proj q x.val (inj.1.mono_target_l cd) col.2.2⟩

variable {e₀ Q₀ S₀ : M.Domain} (dst : Spred_d I e₀ X Q₀ S₀)
local_alias "J₀" => smdl_structure_l I (R := S₀) dst.1.2.1

/-- 两侧的低序数实参完全相同。原公式的其他参数只需取任意名字。 -/
theoremₛ eg_ordinal_truth_l {l₀ n₀ : Nat} {D₀ : UnarySchema l₀} {G₀ : BinarySchema l₀}
    {σ : Env N l₀} (read : Iq_read_d (N := J₀) D₀ G₀ σ
      (fun p y => Eg_denote_d ω V j d χ C p.val y.val))
    (cx : M.MemberSubset χ X) (φ : BinarySchema n₀) (η : Env J₀ n₀) :
    ∃ (ψ : BinarySchema (l₀+n₀+2)) (ρ : Env N (l₀+n₀+2)), ∀ x y (xc : M.mem x χ) (yc : M.mem y χ),
      ψ.denote ρ ⟨x,((ht x).mp xc).1⟩ ⟨y,((ht y).mp yc).1⟩ ↔ φ.denote η ⟨x,cx x xc⟩ ⟨y,cx y yc⟩ := by
  obtain_dep ⟨n,f,p,names⟩ := eg_ordinal_names_l Z hs tw hw ht cw lc vw low dv vx dc src emb crit cd
  obtain_dep ⟨q,μ,eval⟩ := read.binary_l φ η
  obtain_dep ⟨ψ,law⟩ := iq_precompose_l q μ p n f
  refine ⟨ψ,(μ.push f).push n,fun x y xc yc => ?_⟩
  let a : N.Domain := ⟨x,((ht x).mp xc).1⟩
  let b : N.Domain := ⟨y,((ht y).mp yc).1⟩
  apply (law a b).trans
  constructor
  · rintro ⟨u,v,au,bv,test⟩
    exact (eval u v ⟨x,cx x xc⟩ ⟨y,cx y yc⟩ ((names a xc).2 u au) ((names b yc).2 v bv)).mp test
  · intro test
    obtain_dep ⟨u,au⟩ := (names a xc).1
    obtain_dep ⟨v,bv⟩ := (names b yc).1
    exact ⟨u,v,au,bv,(eval u v ⟨x,cx x xc⟩ ⟨y,cx y yc⟩
      ((names a xc).2 u au) ((names b yc).2 v bv)).mpr test⟩

/-- 对内部可定义子集也保持原来的低序数坐标。量词仍按原程序的内部行数编译。 -/
theoremₛ eg_ordinal_subset_l {l₀ : Nat} {D₀ : UnarySchema l₀} {G₀ : BinarySchema l₀}
    {σ : Env N l₀} (read : Iq_read_d (N := J₀) D₀ G₀ σ
      (fun p y => Eg_denote_d ω V j d χ C p.val y.val))
    (cx : M.MemberSubset χ X) (ac : M.MemberSubset A χ)
    (orig : Ra_def_subset_d I ω e₀ X A B) : Ra_def_subset_d I ω c W A B := by
  obtain_dep ⟨n,f,p,names⟩ := eg_ordinal_names_l Z hs tw hw ht cw lc vw low dv vx dc src emb crit cd
  obtainₛ T,both := ⟪W ∪ X⟫
  obtainₛ J,_rel,code := ⟪u,x ∈ T | Eg_denote_d(ω,V,j,d,χ,C,u,x)⟫ using I
  have same (u : N.Domain) (x : J₀.Domain) : M.PairMember I u.val x.val J ↔
      Eg_denote_d ω V j d χ C u.val x.val := (code u.val x.val).trans
    ⟨fun h => h.2.2,fun h => ⟨(both _).mpr (.inl u.property),(both _).mpr (.inr x.property),h⟩⟩
  have diagram : Iq_read_d (N := J₀) D₀ G₀ σ (fun u x => M.PairMember I u.val x.val J) := by
    exact ⟨fun u => (read.domain u).trans (exists_congr fun x => (same u x).symm),
      fun x => (read.onto x).imp fun u => (same u x).mpr,
      fun u v x y ux vy => read.edge ((same u x).mp ux) ((same v y).mp vy)⟩
  have ax : M.MemberSubset A X := fun i ia => cx i (ac i ia)
  have aw : M.MemberSubset A W := fun i ia => ((ht i).mp (ac i ia)).1
  apply orig.quotient_l I Z hw dst hs.1 diagram src.transitive ax aw p
    ⟨Fin.cases n (fun _ => f),fun _ => f⟩
  intro i ia
  have col := names ⟨i,aw i ia⟩ (ac i ia)
  exact ⟨col.1,fun u test => (same u ⟨i,ax i ia⟩).mpr (col.2 u test)⟩

end YesMetaZFC.SetTheory.LargeCardinal
