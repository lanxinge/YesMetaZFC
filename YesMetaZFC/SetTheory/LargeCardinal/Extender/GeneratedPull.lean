import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedSupport

/-! # 从较小支撑到共同支撑

若 a = b ∘ h，在源层内构造 g(s) = f(s ∘ h)。投影 h 是有限自然数列，
故 j(h) = h。将同一个有界方程送往目标，得到 j(g)(b) = j(f)(a)。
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

set_predicate Eg_pull_at_d / eg_pull_at_m (m n d h D f z s) in M :=
  ⟪∃ r ∈ D, Cp0_d(m,n,d,h,s,r) ∧ rd_entry0_sat_l(r,z,f)⟫

theoremₛ eg_pull_at_delta_l {l} (m n d h D f z s : Term l) :
    (eg_pull_at_m m n d h D f z s).IsDelta0 :=
  .existsMem _ (.conj (cp0_delta_l ..) (rd_entry0_delta_l ..))

private set_predicate Eg_pull_d / eg_pull_m (m n d h D E f g B) in M :=
  ⟪∀ s ∈ E, ∃ z ∈ B, rd_entry0_sat_l(s,z,g) ∧ Eg_pull_at_d(m,n,d,h,D,f,z,s)⟫

private theoremₛ eg_pull_delta_l {l} (m n d h D E f g B : Term l) :
    (eg_pull_m m n d h D E f g B).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (eg_pull_at_delta_l ..)))

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include hw src emb crit

theoremₛ Eg_at_d.pull_l (cd : M.MemberSubset χ d') (mw : M.mem m ω) (nw : M.mem n ω)
    (p : Fn0_d m χ a) (q' : Co_inj0_d n χ b) (ab : Eg_sub_d (M := M) a b)
    (rep : Eg_at_d X j d m a y) : Eg_at_d X j d n b y := by
  have cl := src.closed
  have tr := src.transitive
  have dx := crit.source
  have wd := hw.subset_limitOrdinal k (crit.limit_l Z emb)
  have mm := crit.fixed _ (wd _ mw)
  have nn := crit.fixed _ (wd _ nw)
  have mx := tr _ dx _ (wd _ mw)
  have nx := tr _ dx _ (wd _ nw)
  obtain_dep ⟨h,hf,comp⟩ := ab.map_l Z p q'
  have hx := rd_finite_seq_mem_l Z hw cl dx mw (fn0_function_l k
    (hf.mono_target_l (fun i hin => tr _ dx _ (wd _ ((hw.isOrdinal k).transitive n nw i hin)))))
  have hh := crit.fixed_seq_l Z emb (wd _ mw) hx (hf.mono_target_l (crit.ordinal.transitive n (wd _ nw)))
  obtain_dep ⟨D,D',Dx,sp,DD,_⟩ := src.spaces_l Z hw emb crit.image mw
  obtain_dep ⟨E,E',_,sq,EE,es⟩ := src.spaces_l Z hw emb crit.image nw
  obtain_dep ⟨f,fx,fn,f',ff,ay⟩ := rep
  obtain_dep ⟨B,bx,ran⟩ := cl.exists_l k .range fx fx fx
  have orig := (fn.at_l Z.1 sp).retarget_l (C := B) fun r z rz => (ran z).mpr ⟨r,rz⟩
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ eg_pull_at_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ eg_pull_at_delta_l .. }
  let e : Env M 6 := ⟨fun i => [m,n,d,h,D,f].get i,fun _ => X⟩
  have sat z s : φ.toBinarySchema.denote e z s ↔ Eg_pull_at_d m n d h D f z s :=
    readₛ eg_pull_at_sat_l Z.1 ..
  obtain_dep ⟨g,gx,hg,read⟩ := src.uniform_l Z nw sq bx φ e
    (Fin.cases mx (Fin.cases nx (Fin.cases dx (Fin.cases hx (Fin.cases Dx (Fin.cases fx (fun i => i.elim0)))))))
    (by
      intro s se
      obtain_dep ⟨r,step⟩ := cp0_exists_l k hf ((sq s).mp se)
      have rd := (sp r).mpr step.1
      obtain_dep ⟨z,zb,rz⟩ := orig.2.1 r rd
      exact ⟨z,zb,(sat z s).mpr ⟨r,rd,step,rz⟩⟩)
  obtain_dep ⟨B',_,bb⟩ := emb.inject.1.2.2 B bx
  obtain_dep ⟨g',_,gg⟩ := emb.inject.1.2.2 g gx
  have law : Eg_pull_d m n d h D E f g B := fun s se => (hg.2.1 s se).imp fun z h =>
    ⟨h.1,h.2,(sat z s).mp (read s z h.2)⟩
  have lift : Eg_pull_d m n d' h D' E' f' g' B' := by
    transferₛ from law via emb.delta using [mm,nn,crit.image,hh,DD,EE,ff,gg,bb,eg_pull_delta_l] reading eg_pull_sat_l
  have target : Fn0_d D' B' f' := by
    transferₛ from orig via emb.delta using [DD,bb,ff,fn0_delta_l] reading fn0_sat_l
  have bn := q'.1.mono_target_l cd
  obtain_dep ⟨z,_,bz,r,_,val,rz⟩ := lift b ((es b).mpr bn)
  obtain rfl := cp0_unique_l Z.1 hf bn (comp.retarget_l bn) val
  have eq := (fn0_function_l k target).1.2 a z y rz ay
  exact ⟨g,gx,⟨E,sq,hg.mono_target_l (tr _ bx)⟩,g',gg,eq ▸ bz⟩

/-- Jensen 有限基至多读取三个参数。三项可以一次放在同一支撑上。 -/
theoremₛ Eg_span_d.joint_l (cd : M.MemberSubset χ d')
    (u : Eg_span_d ω X j d χ x) (v : Eg_span_d ω X j d χ y) (w : Eg_span_d ω X j d χ z) :
    ∃ n q, M.mem n ω ∧ Co_inj0_d n χ q ∧
      Eg_at_d X j d n q x ∧ Eg_at_d X j d n q y ∧ Eg_at_d X j d n q z := by
  obtain_dep ⟨l,lw,a,fa,ra⟩ := u
  obtain_dep ⟨m,mw,b,fb,rb⟩ := v
  obtain_dep ⟨r,rw,c,fc,rc⟩ := w
  obtain_dep ⟨s,p,sw,fp,ap,bp⟩ := eg_joint_l Z hw lw mw fa.1 fb.1
  obtain_dep ⟨n,q,nw,fq,pq,cq⟩ := eg_joint_l Z hw sw rw fp.1 fc.1
  exact ⟨n,q,nw,fq,ra.pull_l Z hw src emb crit cd lw nw fa.1 fq (ap.trans_l pq),
    rb.pull_l Z hw src emb crit cd mw nw fb.1 fq (bp.trans_l pq),
    rc.pull_l Z hw src emb crit cd rw nw fc.1 fq cq⟩

end YesMetaZFC.SetTheory.LargeCardinal
