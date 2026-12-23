import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Local
open scoped YesMetaZFC.Tactic.Slim

/-! # 根谓词在整棵树上的有界编码
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {P' : M.Domain}
variable {X e P i x y a b r A n z h F u v w α s U W G N : M.Domain}
variable {ρ π O : M.Domain}

/-- 将根谓词 A 的截面像按节点编号。
不要求 A 本身属于根模型。 -/
structure Itp_predicate_d (α z O G A P : M.Domain) : Prop where
  domain : ∀ s, M.mem s P → ∃ i x, M.mem i α ∧ KPair_d M s i x ∧ Ep_at_d O i x
  read : ∀ ⦃i s x⦄, M.mem i α → KPair_d M s i x → Ep_at_d O i x →
    (M.mem s P ↔ ∃ u v, Ep_at_d O z u ∧ Ep_at_d O i v ∧
      M.MemberSubset u A ∧ It_arrow_d G z i u v ∧ M.mem x v)

theoremₛ Itp_predicate_d.unique_l (ext : Extensional M) (one : Itp_predicate_d α z O G A P)
    (two : Itp_predicate_d α z O G A P') : P = P' := by
  apply ext.eq_of_same_members
  intro s
  constructor
  · intro sp
    haveₛ⟨_,_,ia,key,ax⟩ := one.domain _ sp
    exact (two.read ia key ax).mpr ((one.read ia key ax).mp sp)
  · intro sp
    haveₛ⟨_,_,ia,key,ax⟩ := two.domain _ sp
    exact (one.read ia key ax).mpr ((two.read ia key ax).mp sp)

private set_predicate Itp_pred_label_d / itp_pred_label_m (z A X F W s) in M :=
  ⟪∃ a ∈ X, ∃ b ∈ X, rd_entry0_sat_l(a,b,F) ∧
    ∃ i ∈ W, ∃ x ∈ W, ∃ u ∈ W, ∃ v ∈ W,
    kpair0_sat_l(s,i,x) ∧ kpair0_sat_l(a,z,u) ∧ kpair0_sat_l(b,i,v) ∧ u ⊆ A ∧ x ∈ v⟫

private theoremₛ itp_pred_label_delta_l {n} (z A X F W s : Term n) :
    (itp_pred_label_m z A X F W s).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..)
        (.conj (kpair0_delta_l ..) (.conj (.atom ..) (.mem ..)))))))))))

/-- 在传递 KP 模型内，一次构造全部节点的谓词表。只需原树的带标号箭头表。
两个并集同时界住节点号、实参和截面。 -/
theoremₛ itp_predicate_l (k : M.Models KP) (tn : M.TransitiveSet N)
    (ne : Nonempty {x // M.mem x N}) (l : (rt_model_l N ne).Models KP)
    (al : M.mem α N) (on : M.mem O N) (gn : M.mem G N) (za : M.mem z α) (an : M.mem A N) :
    ∃ P, M.mem P N ∧ Itp_predicate_d α z O G A P := by
  haveₛ⟨X,π,F,r,m⟩ := it_rows_l l ⟨α,al⟩ ⟨O,on⟩ ⟨G,gn⟩
  have rows : It_rows_d α O G X.val π.val F.val r.val :=
    m.image_l l k Subtype.val (fun _ _ e => Subtype.ext e) (rt_model_full_l tn ne)
  have cl := rt_rd_closed_l tn ne l k
  haveₛ⟨U,un,first⟩ := cl.exists_l k .union X.property X.property X.property
  haveₛ⟨W,wn,second⟩ := cl.exists_l k .union un un un
  have bound {s i x} (sx : M.mem s X.val) (tag : KPair_d M s i x) :
      M.mem i W ∧ M.mem x W := by
    have pos y (h : y = i ∨ y = x) : M.mem y W := by
      haveₛ⟨w,ws,yw⟩ := (kpair_union_l M tag _).mpr h
      exact (second _).mpr ⟨w,(first _).mpr ⟨s,sx,ws⟩,yw⟩
    exact ⟨pos _ (.inl rfl),pos _ (.inr rfl)⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ set! (s z A X F W) ⟪⌜itp_pred_label_m⌝ₚ(z,A,X,F,W,s)⟫
    delta0 := deltaₛ itp_pred_label_delta_l .. }
  let ρ := envₛ[z,A,X.val,F.val,W]
  have sat s : φ.toUnarySchema.denote ρ s ↔ Itp_pred_label_d z A X.val F.val W s :=
    readₛ itp_pred_label_sat_l k.1 ..
  haveₛ⟨P,pn,read⟩ := rt_delta_sep_l tn ne l φ ρ (by rowₛ [tn _ al _ za,X.property,F.property]) X.property
  refine ⟨P,pn,fun s sp => (rows.tags.nodes s).mp ((read _).mp sp).1,?_⟩
  intro i s x ia tag ax
  have sx := (rows.tags.nodes _).mpr ⟨i,x,ia,tag,ax⟩
  rw [read,and_iff_right sx,sat]
  constructor
  · rintro ⟨a,ax',b,bx,ab,_,_,_,_,u,_,v,_,key,au,bv,sub,xv⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
    exact ⟨u,v,rows.tags.at_l ax' au,rows.tags.at_l bx bv,sub,
      ((rows.arrows _ _ _ _ _ _ au bv).mp ab).2.2,xv⟩
  · rintro ⟨u,v,zu,iv,sub,edge,xv⟩
    haveₛ⟨a,au⟩ := (kp_pair_l k).total z u
    haveₛ⟨b,bv⟩ := (kp_pair_l k).total i v
    have ax' := (rows.tags.nodes _).mpr ⟨z,u,za,au,zu⟩
    have bx := (rows.tags.nodes _).mpr ⟨i,v,ia,bv,iv⟩
    exact ⟨a,ax',b,bx,(rows.arrows _ _ _ _ _ _ au bv).mpr ⟨ax',bx,edge⟩,
      i,(bound sx tag).1,x,(bound sx tag).2,u,(bound ax' au).2,v,(bound bx bv).2,tag,au,bv,sub,xv⟩

end YesMetaZFC.SetTheory.LargeCardinal
