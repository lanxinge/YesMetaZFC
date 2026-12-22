import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Labels

/-! # 可数坍塌中所有可能标记的并

同一个标记图内各项相容。不同图之间可以冲突。
返回的集合记录每个可实现的有序对，不在它上面假设单值性。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {Φ : List Lr_formula}

variable (k : M.Models KP) (tr : M.TransitiveSet N)
    (ne : Nonempty {x // M.mem x N}) (l : (rt_model_l N ne).Models KP)
local_alias "I" => kp_pair_l k
include k tr l
variable (an : M.mem A N) (wn : M.mem W N) (al : M.mem α N) (tn : M.mem T N)
    (pn : M.mem p N) (en : M.mem E N) (rn : M.mem R N) (yn : M.mem Y N) (vn : M.mem V N)
    (pa : M.mem P N) (qn : M.mem Q N) (ln : M.mem L N) (hn : M.mem H N)
include an wn al tn pn en rn yn vn pa qn ln hn

private theoremₛ itb_data_l (proj : Fn0_d A α p) :
    ∃ C J D, M.mem C N ∧ M.mem J N ∧ M.mem D N ∧
      ∀ f, Dpc_select_d C J D f ↔ Itb_marks_d α T A p E R Y P Q L H V W f := by
  obtain_dep ⟨C,cn,prod⟩ := ja_prod_l k (rt_rd_closed_l tr ne l k) an wn
  let φ : Delta0BinarySchema 13 := {
    code := closedₛ itb_link_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 1) .newest
    delta0 := deltaₛ itb_link_delta_l .. }
  let ρ : Env M 13 := ⟨fun i => [A,W,α,T,p,E,R,Y,V,P,Q,L,H].get i,fun _ => T⟩
  have link s t : φ.denote ρ s t ↔ Itb_link_d A W α T p E R Y V P Q L H s t := readₛ itb_link_sat_l (hE := k.1) ..
  obtain_dep ⟨J,jn,rel⟩ := rt_delta_rel_l k tr ne l cn cn φ ρ
    (Fin.cases an (Fin.cases wn (Fin.cases al (Fin.cases tn (Fin.cases pn (Fin.cases en 
      (Fin.cases rn (Fin.cases yn (Fin.cases vn (Fin.cases pa (Fin.cases qn (Fin.cases ln (Fin.cases hn (fun i => i.elim0))))))))))))))
  let ψ : Delta0BinarySchema 4 := {
    code := closedₛ itb_high_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ itb_high_delta_l .. }
  let η : Env M 4 := ⟨fun i => [A,V,α,p].get i,fun _ => A⟩
  have high s i : ψ.denote η s i ↔ Itb_high_d A V α p s i := readₛ itb_high_sat_l (hE := k.1) ..
  obtain_dep ⟨D₀,dn,hit⟩ := rt_requests_l k tr ne l cn al ψ η (Fin.cases an (Fin.cases vn (Fin.cases al (Fin.cases pn (fun i => i.elim0)))))
  obtain_dep ⟨D,dm,req⟩ := rt_graph_requests_l k tr ne l an wn yn cn prod dn
  refine ⟨C,J,D,cn,jn,dm,fun f => ⟨?_,?_⟩⟩
  · rintro ⟨⟨sub,cl⟩,all⟩
    obtain ⟨meet,total,onto⟩ := (req f sub).mp all
    have pairs t (tf : M.mem t f) := (prod t).mp (sub t tf)
    have bound {x a} (xa : Rd_entry_d x a f) : M.mem x A ∧ M.mem a W := by
      obtain_dep ⟨t,tag,tf⟩ := xa
      obtain_dep ⟨u,ua,v,vw,key⟩ := pairs t tf
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
      exact ⟨ua,vw⟩
    have cmp {x a y b} (xa : Rd_entry_d x a f) (yb : Rd_entry_d y b f) :
        Itb_row_d α T p E R Y V P Q L H x a y b := by
      have ⟨xx,aw⟩ := bound xa
      have ⟨yy,bw⟩ := bound yb
      obtain_dep ⟨s,key,sf⟩ := xa
      obtain_dep ⟨t,tag,tf⟩ := yb
      exact (link s t).mp ((rel s t).mp (cl s sf t tf)).2.2 x xx a aw y yy b bw key tag
    refine ⟨⟨pairs,fun x xx => (total x xx).imp fun a h => ⟨(bound h).2,h⟩,
      fun _ _ _ _ _ _ xa xb => (cmp xa xb).1 rfl⟩,onto,?_,fun {_ _ _ _} => cmp⟩
    intro i ia
    obtain_dep ⟨s,sf,ok⟩ := (hit f sub).mp meet i ia
    obtain_dep ⟨x,_,a,av,j,_,tag,xj,le⟩ := (high s i).mp ok
    exact ⟨x,a,j,⟨s,tag,sf⟩,av,xj,le⟩
  · intro marks
    have sub : M.MemberSubset f C := fun t h => (prod t).mpr (marks.labels.1 t h)
    refine ⟨⟨sub,?_⟩,(req f sub).mpr ⟨(hit f sub).mpr ?_,
      fun _ h => (marks.labels.2.1 _ h).imp fun _ v => v.2,marks.onto⟩⟩
    · intro s sf t tf
      refine (rel s t).mpr ⟨sub _ sf,sub _ tf,(link s t).mpr ?_⟩
      exact fun _ _ _ _ _ _ _ _ key tag => marks.compare ⟨s,key,sf⟩ ⟨t,tag,tf⟩
    · intro i ia
      obtain_dep ⟨x,a,j,⟨s,tag,sf⟩,av,xj,le⟩ := marks.cofinal i ia
      obtain ⟨xa,ja⟩ := proj.bound_l xj
      exact ⟨s,sf,(high s i).mpr ⟨x,xa,a,av,j,ja,tag,xj,le⟩⟩

theoremₛ itb_possible_l (proj : Fn0_d A α p) (solve : Lr_choices_d N) :
    ∃ G, M.mem G N ∧ ∀ x a, Rd_entry_d x a G ↔
      ∃ f, Itb_marks_d α T A p E R Y P Q L H V W f ∧ Rd_entry_d x a f := by
  obtain_dep ⟨C,J,D,cn,jn,dn,law⟩ := itb_data_l k tr ne l an wn al tn pn en rn yn vn pa qn ln hn proj
  obtain_dep ⟨G,gn,read⟩ := solve cn jn dn
  refine ⟨G,gn,fun x a => ⟨?_,?_⟩⟩
  · rintro ⟨t,key,tg⟩
    obtain_dep ⟨f,sel,tf⟩ := (read t).mp tg
    exact ⟨f,(law f).mp sel,t,key,tf⟩
  · rintro ⟨f,marks,t,key,tf⟩
    exact ⟨t,key,(read t).mpr ⟨f,(law f).mpr marks,tf⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
