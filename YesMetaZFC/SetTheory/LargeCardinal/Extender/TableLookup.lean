import YesMetaZFC.SetTheory.LargeCardinal.Extender.TablePullback
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableRelation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedSupport
open scoped YesMetaZFC.Tactic.Slim

/-! # 只读低片段即可恢复截断表每一位
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R S j d P A V n t H F q μ E B L s U W G : M.Domain}
variable {K m : M.Domain}

/-- t 是 s 经 q 取出的列。仅在 s 处对逆像 B 查一次片段 G。
P 为输入测试域，K、S 分别是 d 和 μ 上的全部有限列。 -/
set_predicate Ek_lookup_d / ek_lookup_m (ω d μ K S P G A t) in M using (Extensional M) :=
  ⟪∃ m ∈ ω, ∃ n ∈ ω, ∃ q ∈ K, ∃ s ∈ S, ∃ B ∈ P,
    Fn0_d(n,m,q) ∧ Co_inj0_d(m,μ,s) ∧ Cp0_d(n,m,μ,q,s,t) ∧
    Ek_pull_d(m,n,d,q,A,K,B) ∧ rd_entry0_sat_l(s,B,G)⟫

theoremₛ ek_lookup_delta_l {l} (ω d μ K S P G A t : Term l) :
    (ek_lookup_m ω d μ K S P G A t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (fn0_delta_l ..) (.conj (co_inj0_delta_l ..) (.conj (cp0_delta_l ..)
      (.conj (ek_pull_delta_l ..) (rd_entry0_delta_l ..)))))))))

variable {N Q K' D E' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : Ep_source_d I ω d K V R) (space : Fseq_space_d I ω μ S)
    (map : Ra_delta_map_d k V W j) (trace : Eg_trace_d ω d L V j F)
    (low : M.MemberSubset μ L) (domain : Ek_tests_d ω d V P)
    (piece : Eg_piece_d ω μ F P G) (table : Ek_table_d ω d μ V U E)
    (image : Ex_derived_d j S E) (subst : Ek_subst_d ω d μ E)
include src space map trace low domain piece table image subst

theoremₛ Ex_derived_d.lookup_l (ax : Rd_entry_d A X E) (ts : M.mem t S) :
    M.mem t X ↔ Ek_lookup_d ω d μ K S P G A t := by
  have hw := src.omega
  have ask {m n q s B} (mw : M.mem m ω) (nw : M.mem n ω)
      (fn : Fn0_d n m q) (inj : Co_inj0_d m μ s) (cp : Cp0_d n m μ q s t)
      (bp : M.mem B P) (pull : Ek_pull_d m n d q A K B) :
      Rd_entry_d s B G ↔ M.mem t X := by
    have test := (domain _).mp bp
    obtain ⟨ar,law⟩ := pull.read_l Z src mw fn test
    haveₛ⟨Y,by'⟩ := table.total_l test
    haveₛ⟨H,bh,cut⟩ := image _ _ by'
    have sk := (space _).mpr ⟨m,mw,fn0_function_l k inj.1⟩
    have onSeed := piece.test_l Z map trace low mw inj bp ar bh
    have coord := subst n nw m mw q A B X Y fn ax by' law s t inj.1 cp
    exact onSeed.trans (((cut s).trans (and_iff_right sk)).symm.trans coord)
  constructor
  · intro tx
    haveₛ⟨n,nw,ft⟩ := (space _).mp ts
    have fn := fn0_of_function_l k ft
    haveₛ⟨m,s,mw,inj,sub,_⟩ := eg_joint_l Z hw nw nw fn fn
    haveₛ⟨q,fq,cp⟩ := sub.map_l Z fn inj
    haveₛ⟨qk,B,test,pull⟩ := src.pullback_l Z mw nw fq (table.read_l ax).1.1
    have bp := (domain _).mpr test
    exact ⟨m,mw,n,nw,q,qk,s,(space _).mpr ⟨m,mw,fn0_function_l k inj.1⟩,B,bp,fq,inj,cp,pull,
      (ask mw nw fq inj cp bp pull).mpr tx⟩
  rintro ⟨m,mw,n,nw,q,_,s,_,B,bp,fq,inj,cp,pull,hit⟩
  exact (ask mw nw fq inj cp bp pull).mp hit

/-- 在含有测试域及相应真片段的传递源中一次形成整张表。
构造式的参数中没有树、施加图或全部扩张子。 -/
theoremₛ Ex_derived_d.inside_l (dst : Ep_source_d I ω μ S N Q)
    (dn : M.mem d N) (pn : M.mem P N) (gn : M.mem G N) : M.mem E N := by
  haveₛ⟨c,m⟩ := dst.code
  haveₛ⟨K',kn,sk⟩ := (dst.sequences_l k).1 d dn
  obtain rfl := Z.1.eq_of_same_members K K' fun t => (src.finite_l k _).trans (sk t).symm
  let φ : BinarySchema 7 := {code := closedₛ set! (t A ω d μ K S P G)
    ⟪⌜ek_lookup_m⌝ₚ(ω,d,μ,K,S,P,G,A,t)⟫}
  let ρ := envₛ[ω,d,μ,K,S,P,G]
  have read A t : φ.denote ρ A t ↔ Ek_lookup_d ω d μ K S P G A t :=
    readₛ ek_lookup_sat_l Z.1 ..
  haveₛ⟨E',D,en,_,fn,eval⟩ := sc_separation_function_l Z dst.omega dst.transitive m dst.theory φ
    (by simp only [φ,schema_read]; exact ek_lookup_delta_l ..)
    ρ (by rowₛ [dst.omega_mem,dn,dst.cardinal_mem,kn,dst.finite.mem_l,pn,gn]) pn dst.finite.mem_l
  have first := table
  haveₛ⟨P',_,p,_,fe⟩ := first
  obtain rfl := Z.1.eq_of_same_members P P' fun x => (domain x).trans (p x).symm
  suffices E = E' from this.symm ▸ en
  apply fe.ext_l Z.1 fn
  intro A ap
  haveₛ⟨X,_,ax⟩ := fe.2.1 _ ap
  haveₛ⟨Y,_,ay⟩ := fn.2.1 _ ap
  haveₛ⟨H,_,cut⟩ := image _ _ ax
  suffices X = Y from ⟨X,ax,this.symm ▸ ay⟩
  apply Z.1.eq_of_same_members
  intro t
  rw [eval _ _ ay,read]
  have law := image.lookup_l Z src space map trace low domain piece table subst ax (t := t)
  exact ⟨fun tx => ⟨((cut _).mp tx).1,(law ((cut _).mp tx).1).mp tx⟩,fun h => (law h.1).mpr h.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
