import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Block

/-! # 纯理论整表的继承步
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r A n z t h H D : M.Domain}
variable {F q p u v w β m E E' B J L Q s T U G T' A' ρ σ ν : M.Domain}
variable {θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
section

variable {kind : Ru_kind M}
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z uq
variable (ht : Ra_height_d β Y)
include ht

theoremₛ Eu_quot_d.preserve_zero_l (hx : Ra_height_d θ X) (src : Rth_base_d k ω c X θ A)
    (dst : Rth_base_d k ω b Y β E) : Eu_preserve_d ω d L F J A θ E := by
  intro p q r a x T pa qx rt hit
  refine dst.read_l.mpr ⟨uq.hit_bound_l Z hx ht pa qx rt hit,(uq.collapse.function.bound_l qx).2,
    (uq.collapse.function.bound_l rt).2,uq.table_l Z pa qx rt ?_⟩
  exact (eu_hit_l.mp hit).mono_l fun _ _ h i y t pi qy rt' =>
    (src.read_l.mp (h _ _ _ pi qy rt').2).2.2.2

end

variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S (.step θ m D σ))
include Z uq
variable (ht : Ra_height_d β Y)
include ht

/-- 从本行的投射和整表一致，推出下一行每张已有整表的一致。
逐个取目标条目的名字，将“属于候选表”和“下一行存在块为真”
都还原为正条件上的判断。 -/
theoremₛ Eu_quot_d.preserve_next_l (lev : Rth_level_d k ω c X θ n A ρ)
    (dst : Rth_level_d k ω b Y β n E ν) (access : Eu_access_d k ω θ m D σ uq.source.model n)
    (img : Eu_image_d ω X Y d L F J j ρ ν) (keep : Eu_preserve_d ω d L F J A ρ E)
    (left : Rth_next_d k ω c X θ A ρ A') (right : Rth_next_d k ω b Y β E ν E') :
    Eu_preserve_d ω d L F J A' θ E' := by
  intro p q r a x T pa qx rt hit
  have hw := uq.source.omega
  haveₛ⟨⟨_,_,⟨_,oa,lx⟩,_,_,_,ob,ly⟩,cy⟩ := uq.level_l Z
  haveₛ⟨_,_,og,lu,old⟩ := uq.order
  have sep := uq.source.separates_l Z uq.measures og lu old
  have inside {p a} (pa : Rd_entry_d p a J) := (uq.collapse.function.bound_l pa).2
  have node {p a} (pa : Rd_entry_d p a J) := (uq.raw.node _).mp (uq.collapse.function.bound_l pa).1
  haveₛ⟨u,ux⟩ := uq.source.model.1.2.1
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx ux).1
  have sx : M.MemberSubset ρ X := fun _ h =>
    ((uq.source.ready.1 _).mp (lev.unfold_l.2.1.sub_l ot _ h)).1
  have ab := uq.hit_bound_l Z uq.source.ready.1 ht pa qx rt hit
  haveₛ⟨T',tab⟩ := rth_positive_exists_l Z hw b Y E ν a x
  haveₛ⟨φ,s1,hc,read⟩ := rg_block_formula_l Z hw
  have truth := read ob ly uq.target cy img.sub (inside pa) (inside qx) tab
  have same z (zy : M.mem z Y) : M.mem z T ↔ M.mem z T' := by
    haveₛ⟨s,_,sz⟩ := uq.collapse.onto _ zy
    let ps : Fin 3 → M.Domain := fun i => [s,p,q].get i
    let v : Fin 3 → M.Domain := fun i => [z,a,x].get i
    have vals : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
    have mem := (uq.raw.member_l Z hw uq.measures sep uq.collapse sz rt).trans (ew_cmp_iff_l false)
    have law := (truth z zy).trans (uq.block_los_l Z lev dst img keep s1 hc access vals)
    rw [mem,law]
    constructor
    · intro yes
      refine (yes.and_l Z uq.measures hw (eu_hit_l.mp hit)).mono_l fun e fe h w eval => ?_
      haveₛ⟨t,_,rt',_⟩ := (node rt).value_l k fe
      have tab' := (left.read_l.mp (h.2 _ _ _ (eval 1) (eval 2) rt').2).2.2.2
      have wx (i : Fin 3) : M.mem (w i) X := by
        haveₛ⟨u,ux,_,unit⟩ := (node (vals i)).value_l k fe
        exact unit _ (eval i) ▸ ux
      have eq : (fun i : Fin 3 => [w 0,w 1,w 2].get i) = w := by rowₛ
      exact eq ▸ (read oa lx uq.source.model uq.source.amenable sx (wx 1) (wx 2) tab' _ (wx 0)).mp
        (h.1 _ _ (eval 0) rt')
    intro yes
    refine (Ew_big_d.and_l Z uq.measures hw yes (eu_hit_l.mp hit)).mono_l fun e fe h u t su rt' => ?_
    haveₛ⟨i,ix,pi,_⟩ := (node pa).value_l k fe
    haveₛ⟨y,yx,qy,_⟩ := (node qx).value_l k fe
    haveₛ⟨w,wx,_,unit⟩ := (node sz).value_l k fe
    have ux := unit _ su ▸ wx
    have tab' := (left.read_l.mp (h.2 _ _ _ pi qy rt').2).2.2.2
    exact (read oa lx uq.source.model uq.source.amenable sx ix yx tab' u ux).mpr
      (h.1 (fun j => [u,i,y].get j) (by rowₛ))
  haveₛ⟨l,succ,_⟩ := hw.1.2 _ lev.unfold_l.1
  have row : Rth_table_d k ω b Y β l a x T' := .inr ⟨n,succ.predecessor_mem,E,ν,succ,dst,tab⟩
  have sub := row.bounded_l Z hw cy.1 (ja_nat_subset_l Z hw ly (inside pa)) (uq.collapse.transitive _ (inside pa))
  have eq := Z.1.eq_of_same_members T T' fun z =>
    ⟨fun h => (same z (uq.collapse.transitive _ (inside rt) _ h)).mp h,fun h => (same z (sub _ h)).mpr h⟩
  exact right.read_l.mpr ⟨ab,inside qx,inside rt,eq.symm ▸ tab⟩

end YesMetaZFC.SetTheory.LargeCardinal
