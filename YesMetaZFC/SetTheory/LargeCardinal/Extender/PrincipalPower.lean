import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LevelTransfer
import YesMetaZFC.Model.SetTheory.Source.Rudimentary
import YesMetaZFC.SetTheory.InnerModel.Separation.Enclosure

/-! # 从主测度收回各有限幂的相对幂集

若 B 是 κⁿ 的非空旧子集，取 a ∈ B。主测度 F(a) 接受 B，
所以所有这样的 B 都在测度表的值域之并中。加入空集后作一次有界分离。
这里不使用极大滤子的子集二择，也不预设任何幂集公理。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open FilterZF
variable {O K D₁' H₁ r₂ P₁ D₁ V₁ X₁ Y₁ : M.Domain}


variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tr : M.TransitiveSet X) (code : Smem_d I c X R) (loc : It_local_d I ω X R κ L F)
include tr code loc

theoremₛ It_local_d.principal_hit_l (nw : M.mem n ω) (space : Ep_space_d κ n D)
    (bx : M.mem B X) (sub : M.MemberSubset B D) (ab : M.mem a B) :
    ∃ U, Rd_entry_d a U F ∧ M.mem B U := by
  obtain_dep ⟨wx,kx,lx,fx,sat⟩ := (it_local_mem_l I ⟨c,code⟩).mp loc
  let ne : Nonempty {x // M.mem x X} := ⟨⟨ω,wx⟩⟩
  let N := rt_model_l X ne
  let i : N.Domain := ⟨n,tr _ wx _ nw⟩
  let v : N.Domain := ⟨a,tr _ bx _ ab⟩
  let d : N.Domain := ⟨κ,kx⟩
  let t : N.Domain := ⟨L,lx⟩
  let e : N.Domain := ⟨F,fx⟩
  have he := rt_model_ext_l Z.1 tr ne
  have ord := (loc.ordinals_l k tr ⟨c,code⟩).2
  have pre := ((Formula.satisfies_conj_iff _ _ _).mp sat).1
  simp only [ex_pre_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at pre
  have kl : M.mem κ L := pre.2.2.2.2.1
  obtain_dep ⟨_,_,_,_,_,_,family,_,_,_,_,principal,_⟩ := pre
  have measures := (em_family_sat_l he _ _ _ _ _).mp family
  have fn : Fn0_d n κ a := (space _).mp (sub _ ab)
  obtain_dep ⟨U,hit⟩ := measures.total i v nw
    ((rt_fn_l tr ne Z.1 i t v).mpr (fn.mono_target_l (ord.transitive _ kl)))
  have h := (ex_principal_sat_l he _ _ _ _).mp principal i v U nw
    ((rt_fn_l tr ne Z.1 i d v).mpr fn) hit ⟨B,bx⟩
  exact ⟨U.val,(rt_entry_l tr ne Z.1 v U e).mp hit,h.mpr
    ⟨fun s sb => (rt_fn_l tr ne Z.1 i d s).mpr ((space _).mp (sub _ sb)),ab⟩⟩

omit tr code loc in
/-- 集合图各行的并。所有元数的正测试都属于这同一个集合。 -/
theoremₛ measure_union_l (k : M.Models KP) (cl : Rd_closed_d X) (fx : M.mem F X) :
    ∃ U, M.mem U X ∧ ∀ B, M.mem B U ↔ ∃ a W, Rd_entry_d a W F ∧ M.mem B W := by
  obtain_dep ⟨T,tx,ran⟩ := cl.exists_l k .range fx fx fx
  obtain_dep ⟨U,ux,un⟩ := cl.exists_l k .union tx tx tx
  refine ⟨U,ux,fun B => (un B).trans ⟨?_,?_⟩⟩
  · rintro ⟨W,wt,bw⟩
    obtain_dep ⟨a,aw⟩ := (ran W).mp wt
    exact ⟨a,W,aw,bw⟩
  · rintro ⟨a,W,aw,bw⟩
    exact ⟨W,(ran W).mpr ⟨a,aw⟩,bw⟩

theoremₛ It_local_d.finite_power_l (hw : M.IsOmega ω) (theory : Sc_theory_d I ω X R)
    (nw : M.mem n ω) (dx : M.mem D X) (space : Ep_space_d κ n D) :
    ∃ Q, M.mem Q X ∧ Source_d X D Q := by
  have cl := theory.rud_l Z hw tr code
  obtain_dep ⟨U,ux,un⟩ := measure_union_l k cl loc.2.2.2.1
  obtain_dep ⟨o,ox,zero⟩ := cl.exists_l k .diff dx dx dx
  obtain_dep ⟨V,vx,add⟩ := rd_insert_closed_l k cl ux ox
  let φ : UnarySchema 1 := {code := closedₛ Formula.subset .newest (.bound 1)}
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  have sat B : φ.denote ρ B ↔ M.MemberSubset B D := readₛ Formula.satisfies_subset_iff ..
  obtain_dep ⟨Q,qx,read⟩ := sc_separate_source_l I Z hw tr code theory φ (.atom ..) ρ (fun _ => dx) vx
  refine ⟨Q,qx,fun B => (read B).trans ⟨fun h => ⟨tr _ vx _ h.1,(sat _).mp h.2⟩,?_⟩⟩
  rintro ⟨bx,sub⟩
  refine ⟨(add B).mpr ?_,(sat _).mpr sub⟩
  by_cases pos : ∃ a, M.mem a B
  · obtain ⟨a,ab⟩ := pos
    obtain_dep ⟨W,aw,bw⟩ := loc.principal_hit_l Z tr code nw space bx sub ab
    exact .inl ((un B).mpr ⟨a,W,aw,bw⟩)
  · exact .inr (Z.1.eq_of_same_members B o fun x => iff_of_false (fun xb => pos ⟨x,xb⟩)
      fun xo => ((zero x).mp xo).2 ((zero x).mp xo).1)

end YesMetaZFC.SetTheory.LargeCardinal
