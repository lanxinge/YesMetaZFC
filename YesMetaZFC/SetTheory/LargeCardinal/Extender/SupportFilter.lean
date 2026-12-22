import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedNormal

/-! # 由有限支撑分量得到柱集滤子

把支撑看作 ζ 中互异坐标的有限列。完整赋值 e:ζ→d 在支撑 a 上
取值 e∘a。若一条性质只须其中一列落入给定大集就成立，称它在大集上成立。
合并支撑后可同时使用两条性质。这里只对各分量实际测量的源内集合使用二择。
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
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open FilterZF

structure Ew_source_d (l : M.Models KP) (ω d ζ X F : M.Domain) : Prop where
  nonempty : ∃ x, M.mem x d
  measures : Em_source_d ω d ζ X F
  coherent : Ec_source_d (kp_pair_l l) ω d ζ X F
  inside : ∀ {a U P}, Rd_entry_d a U F → M.mem P U → M.mem P X

theoremₛ Es_family_d.direct_l (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ne : ∃ x, M.mem x d)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F) :
    Ew_source_d k ω d ζ V F := by
  have src := ja_generated_source_l Z hw ob lv (map.inject.1.input_mem_of_pairMember dz)
  refine ⟨ne,fam.measures_l Z map hw src dz seq,fam.compatible_l Z hw ob lv map dz,?_⟩
  intro a U P au pu
  obtain_dep ⟨_,_,_,_,_,read⟩ := (fam.2.2 a U).mp au
  balance [map.inject.1.input_mem_of_pairMember] via [(read P).mp pu]

theoremₛ Es_family_d.supports_l (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ne : ∃ x, M.mem x d) (agree : Ra_agree_d d V X)
    (cx : Rd_closed_d X) (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F) :
    Ew_source_d k ω d ζ X F := by
  have powers := agree.powers_l Z hw ob lv cx
  have seed := fam.direct_l Z hw ob lv ne map dz seq
  exact ⟨ne,seed.measures.transfer_l powers,seed.coherent.transfer_l Z powers,
    fun au pu => agree.sub _ (seed.inside au pu)⟩

def Ew_forces_d (d ζ n a P : M.Domain) (φ : M.Domain → Prop) : Prop :=
  ∀ e, Fn0_d ζ d e → ∀ t, Cp0_d n ζ d a e t → M.mem t P → φ e

def Ew_big_d (ω d ζ F : M.Domain) (φ : M.Domain → Prop) : Prop :=
  ∃ n a U P, M.mem n ω ∧ Co_inj0_d n ζ a ∧ Rd_entry_d a U F ∧ M.mem P U ∧
    Ew_forces_d d ζ n a P φ

variable {φ ψ : M.Domain → Prop}

theoremₛ Ew_big_d.mono_l (h : Ew_big_d ω d ζ F φ)
    (imp : ∀ e, Fn0_d ζ d e → φ e → ψ e) : Ew_big_d ω d ζ F ψ := by
  obtain_dep ⟨n,a,U,P,nw,inj,au,pu,hit⟩ := h
  exact ⟨n,a,U,P,nw,inj,au,pu,fun e he t at' tp => imp e he (hit e he t at' tp)⟩

include Z in
/-- 每份单射支撑上的指定元组都能延拓为完整赋值。 -/
theoremₛ ew_extend_l (ne : ∃ x, M.mem x d) (inj : Co_inj0_d n ζ a) (fn : Fn0_d n d t) :
    ∃ e, Fn0_d ζ d e ∧ Cp0_d n ζ d a e t := by
  obtain_dep ⟨u,ud⟩ := ne
  obtainₛ e,fe,read := ⟪i ∈ ζ ↦ x ∈ d | (∃ r ∈ n, rd_entry0_sat_l(r,i,a) ∧ rd_entry0_sat_l(r,x,t)) ∨
    ((¬ ∃ r ∈ n, rd_entry0_sat_l(r,i,a)) ∧ x = u)⟫ using I
  case total =>
    intro i _
    by_cases used : ∃ r, M.mem r n ∧ Rd_entry_d r i a
    · obtain_dep ⟨r,rn,ri⟩ := used
      obtain_dep ⟨x,_,rx⟩ := fn.2.1 r rn
      exact ⟨x,.inl ⟨r,rn,ri,rx⟩⟩
    · exact ⟨u,.inr ⟨used,rfl⟩⟩
  case bound =>
    rintro i x _ (⟨r,_,_,rx⟩ | ⟨_,rfl⟩)
    · exact (fn.bound_l rx).2
    · exact ud
  case unique =>
    rintro i _ x y (⟨r,rn,ri,rx⟩ | ⟨out,rfl⟩) (⟨s,sn,si,sy⟩ | ⟨no,rfl⟩)
    · obtain rfl := ((co_inj0_iff_l k).mp inj).2 r s i ri si
      exact (fn0_function_l k fn).1.2 r x y rx sy
    · exact (no ⟨r,rn,ri⟩).elim
    · exact (out ⟨s,sn,si⟩).elim
    · rfl
  refine ⟨e,fn0_of_function_l k fe,fn,fun r rn => ?_⟩
  obtain_dep ⟨i,iz,ri⟩ := inj.1.2.1 r rn
  obtain_dep ⟨x,xd,rx⟩ := fn.2.1 r rn
  exact ⟨i,iz,x,xd,ri,(read i x).mpr ⟨iz,.inl ⟨r,rn,ri,rx⟩⟩,rx⟩

variable (base : Ew_source_d k ω d ζ X F)
include base

theoremₛ Ew_big_d.point_l (h : Ew_big_d ω d ζ F φ) : ∃ e, Fn0_d ζ d e ∧ φ e := by
  obtain_dep ⟨n,a,U,P,nw,inj,au,pu,hit⟩ := h
  obtain_dep ⟨m,D,_,fn,sp,ultra⟩ := base.measures.measure a U au
  obtain rfl := inj.1.domain_eq_l Z.1 fn
  obtain_dep ⟨t,tp⟩ := ultra.proper P pu
  obtain_dep ⟨e,he,eq⟩ := ew_extend_l Z base.nonempty inj ((sp t).mp (ultra.base.bounds _ pu _ tp))
  exact ⟨e,he,hit e he t eq tp⟩

theoremₛ Ew_forces_d.pull_l (mw : M.mem m ω) (nw : M.mem n ω)
    (a₀ : Co_inj0_d m ζ a) (b₀ : Co_inj0_d n ζ r) (sub : Eg_sub_d (M := M) a r)
    (au : Rd_entry_d a U F) (rv : Rd_entry_d r V F) (pu : M.mem P U)
    (h : Ew_forces_d d ζ m a P φ) : ∃ Q, M.mem Q V ∧ Ew_forces_d d ζ n r Q φ := by
  obtain_dep ⟨l,D,_,fn,sp,ultra⟩ := base.measures.measure a U au
  obtain rfl := a₀.1.domain_eq_l Z.1 fn
  obtain_dep ⟨g,fg,proj⟩ := sub.map_l Z a₀.1 b₀
  have ar : Eg_arity_d d m P := fun s h => (sp s).mp (ultra.base.bounds _ pu _ h)
  obtain_dep ⟨Q,read,eq⟩ := base.coherent m n g r a U V P mw nw (base.inside au pu) fg b₀.1 proj rv au ar
  refine ⟨Q,eq.mpr pu,?_⟩
  intro e he t ct tq
  obtain_dep ⟨_,v,vp,step⟩ := (read t).mp tq
  exact h e he v (Cp0_d.assoc_l b₀.1 fg proj he ct step) vp

variable (hw : M.IsOmega ω)
include hw

theoremₛ Ew_source_d.all_l (h : ∀ e, Fn0_d ζ d e → φ e) : Ew_big_d ω d ζ F φ := by
  obtain_dep ⟨z,empty,zw⟩ := hw.1.1
  have fn : Fn0_d z ζ z := ⟨fun _ h => (empty _ h).elim,fun _ h => (empty _ h).elim,
    fun _ h => (empty _ h).elim⟩
  obtain_dep ⟨U,zu⟩ := base.measures.total z z zw fn
  obtain_dep ⟨_,D,_,_,_,ultra⟩ := base.measures.measure z U zu
  exact ⟨z,z,U,D,zw,⟨fn,fun i h => (empty i h).elim⟩,zu,ultra.base.top,fun e he _ _ _ => h e he⟩

theoremₛ Ew_big_d.and_l (u : Ew_big_d ω d ζ F φ) (v : Ew_big_d ω d ζ F ψ) :
    Ew_big_d ω d ζ F (fun e => φ e ∧ ψ e) := by
  obtain_dep ⟨m,a,U,P,mw,inj,au,pu,h⟩ := u
  obtain_dep ⟨n,r,V,Q,nw,tag,rv,qv,g⟩ := v
  obtain_dep ⟨l,c,lw,key,ac,rc⟩ := eg_joint_l Z hw mw nw inj.1 tag.1
  obtain_dep ⟨W,cw⟩ := base.measures.total l c lw key.1
  obtain_dep ⟨A,aw,left⟩ := h.pull_l Z base mw lw inj key ac au cw pu
  obtain_dep ⟨B,bw,right⟩ := g.pull_l Z base nw lw tag key rc rv cw qv
  obtain_dep ⟨_,_,_,_,_,ultra⟩ := base.measures.measure c W cw
  obtain_dep ⟨T,tw,ta,tb⟩ := ultra.base.meet A B aw bw
  exact ⟨l,c,W,T,lw,key,cw,tw,fun e he t ct h =>
    ⟨left e he t ct (ta _ h),right e he t ct (tb _ h)⟩⟩

theoremₛ Ew_big_d.compatible_l (u : Ew_big_d ω d ζ F φ) (v : Ew_big_d ω d ζ F ψ) :
    ∃ e, Fn0_d ζ d e ∧ φ e ∧ ψ e := (u.and_l Z base hw v).point_l Z base

end YesMetaZFC.SetTheory.LargeCardinal
