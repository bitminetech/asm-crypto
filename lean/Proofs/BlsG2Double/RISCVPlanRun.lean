import Proofs.BlsG2Double.RISCVRunSite
import Proofs.BlsG2Double.RISCVDecode

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG2Double.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul (reduced)
open Crypto.RISCV64.SailPort (evenAddress_add)

def WorkCanonical (work : Fin 5 → Option Pair) : Prop := ∀ i x, work i = some x → reduced x

private theorem read_canonical {input : Fin 3 → Pair} {work : Fin 5 → Option Pair}
    (ip : ∀ i, reduced (input i)) (tmp : WorkCanonical work)
    {operand : Operand} {x : Pair} (read : operand.read input work = some x) : reduced x := by
  cases operand with
  | input i => exact (Option.some.inj read) ▸ ip i
  | temporary i => exact tmp i x read

theorem exact_plan : sites.map Prod.fst = stages := by decide +kernel

inductive StagesWalk {base : Addr} (c : Invocation base) :
    List (Stage × Nat) → CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : StagesWalk c [] s [] s
  | cons {stage : Stage} {site : Nat} {left : List (Stage × Nat)} {s next out : CPU}
      {front rest : List (List Access)}
      (atStart : AtWrapper c.cpu s (site-argumentBytes stage))
      (head : StageWalk c stage site s front)
      (walk : StagesWalk c left next rest out) :
      StagesWalk c ((stage,site)::left) s (front ++ rest) out

theorem run_plan {base : Addr} (c : Invocation base) {plan : List (Stage × Nat)}
    {s : CPU} {offset : Nat} {input : Fin 3 → Pair}
    {work result : Fin 5 → Option Pair}
    (code : checkedSites plan offset = true)
    (subset : ∀ p ∈ plan, p ∈ sites) (atStart : AtWrapper c.cpu s offset)
    (view : View (layout c.cpu) s.mem input work)
    (canonical : ∀ i, reduced (input i)) (temps : WorkCanonical work)
    (calculated : runPlan residue input work (plan.map Prod.fst) = some result) :
    ∃ out trace, Path c.cpu s trace out ∧ StagesWalk c plan s trace out ∧ AtWrapper c.cpu out 220 ∧
      View (layout c.cpu) out.mem input result ∧
      PlanExecution (layout c.cpu) (plan.map Prod.fst) s.mem out.mem := by
  induction plan generalizing s offset work with
  | nil =>
    have same : offset = 220 := beq_iff_eq.mp code
    have resultSame : work = result := Option.some.inj calculated
    exact ⟨s,[],.nil _,.nil _,same ▸ atStart,resultSame ▸ view,.nil _⟩
  | cons pair tail ih =>
    obtain ⟨stage,site⟩ := pair
    simp only [checkedSites,Bool.and_eq_true,beq_iff_eq] at code
    obtain ⟨⟨⟨address,siteEven⟩,fragment⟩,tailCode⟩ := code
    have baseEven : c.cpu.pc.toNat % 2 = 0 := c.placed.even .wrapper
    have offEven : (BitVec.ofNat 64 (site+4)).toNat % 2 = 0 := by
      rw [BitVec.toNat_ofNat]
      omega
    have even : (c.cpu.pc+BitVec.ofNat 64 (site+4)).toNat % 2 = 0 := by
      rw [BitVec.toNat_add]
      omega
    cases a : stage.left.read input work with
    | none => simp [runPlan,a] at calculated
    | some x =>
      cases b : stage.right.read input work with
      | none => simp [runPlan,a,b] at calculated
      | some y =>
        have lv : reduced (operandValue (layout c.cpu) s.mem stage.left) := by
          rw [view.read a]; exact read_canonical canonical temps a
        have rv : reduced (operandValue (layout c.cpu) s.mem stage.right) := by
          rw [view.read b]; exact read_canonical canonical temps b
        have fresh : stage.fresh := plan_fresh stage (by
          rw [← exact_plan]
          exact List.mem_map.mpr ⟨(stage, site), subset _ List.mem_cons_self, rfl⟩)
        obtain ⟨_,_,linked,stageTrace,next,effect⟩ := stage_run c stage atStart address fragment even fresh lv rv
        have visible := effect.updates_view view (layout_valid c) a b
        have newTemps : WorkCanonical (fun i => if i = stage.output then some (residue stage.operation x y) else work i) := by
          intro i n seen
          dsimp only at seen
          by_cases here : i = stage.output
          · rw [if_pos here] at seen
            rw [← Option.some.inj seen]
            exact residue_canonical stage.operation x y
          · rw [if_neg here] at seen
            exact temps i n seen
        obtain ⟨out,rest,tailPath,traced,final,output,writes⟩ :=
          ih tailCode (fun p h => subset p (List.mem_cons_of_mem _ h)) next visible newTemps (by simpa [runPlan,a,b] using calculated)
        have before : AtWrapper c.cpu s (site-argumentBytes stage) :=
          (show offset = site-argumentBytes stage by omega) ▸ atStart
        exact ⟨out,_,linked.append tailPath,.cons before stageTrace traced,final,output,.cons effect writes⟩

end Crypto.BlsG2Double.RISCV64
