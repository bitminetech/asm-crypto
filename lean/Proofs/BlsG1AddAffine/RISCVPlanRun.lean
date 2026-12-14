import Proofs.BlsG1AddAffine.RISCVRunSite
import Proofs.BlsG1AddAffine.RISCVDecode

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.BlsG1Double (Operation)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpNeg (modulus)
open Crypto.RISCV64.SailPort (evenAddress_add)

def WorkCanonical (work : Fin 13 → Option Nat) : Prop := ∀ i x, work i = some x → x < modulus

private theorem read_canonical {first : Fin 3 → Nat} {second : Fin 2 → Nat} {work : Fin 13 → Option Nat}
    (fp : ∀ i, first i < modulus) (sp : ∀ i, second i < modulus) (tmp : WorkCanonical work)
    {operand : Operand} {x : Nat} (read : operand.read first second work = some x) : x < modulus := by
  cases operand with
  | first i => exact (Option.some.inj read) ▸ fp i
  | second i => exact (Option.some.inj read) ▸ sp i
  | temporary i => exact tmp i x read

def replaySites : List (Stage × Nat) → Nat → Nat → Bool
  | [], cursor, end_ => cursor == end_
  | (stage, site) :: tail, cursor, end_ =>
    (cursor + argumentBytes stage == site) && (site % 2 == 0) &&
      checkFragment riscvInstructions cursor (transfer stage site) && replaySites tail (site+4) end_

theorem exact_sites : replaySites projectionSites 0x98 0xc8 = true ∧
    replaySites genericSites 0x17e 0x256 = true := by decide +kernel

inductive StagesWalk (c : CPU) : List (Stage × Nat) → CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : StagesWalk c [] s [] s
  | cons {stage : Stage} {site : Nat} {left : List (Stage × Nat)} {s next out : CPU}
      {rest : List (List Access)}
      (atStart : AtWrapper c s (site-argumentBytes stage))
      (arrived : next = dispatchOutput stage site s)
      (walk : StagesWalk c left next rest out) :
      StagesWalk c ((stage,site)::left) s (siteEvents stage site s ++ rest) out

theorem run_plan {base : Addr} (c : Invocation base) {plan : List (Stage × Nat)}
    {s : CPU} {offset finish : Nat} {first : Fin 3 → Nat} {second : Fin 2 → Nat}
    {work result : Fin 13 → Option Nat}
    (code : replaySites plan offset finish = true)
    (belongs : ∀ stage ∈ plan.map Prod.fst, stage ∈ projectionStages ++ genericStages)
    (atStart : AtWrapper c.cpu s offset)
    (view : View (layout c.cpu) s.mem first second work)
    (p : ∀ i, first i < modulus) (q : ∀ i, second i < modulus) (temps : WorkCanonical work)
    (calculated : runPlan Operation.residue first second work (plan.map Prod.fst) = some result) :
    ∃ out trace, Path c.cpu s trace out ∧ StagesWalk c.cpu plan s trace out ∧ AtWrapper c.cpu out finish ∧
      View (layout c.cpu) out.mem first second result ∧
      PlanExecution (layout c.cpu) (plan.map Prod.fst) s.mem out.mem := by
  induction plan generalizing s offset work with
  | nil =>
    have same : offset = finish := beq_iff_eq.mp code
    have resultSame : work = result := Option.some.inj calculated
    exact ⟨s,[],.nil _,.nil _,same ▸ atStart,resultSame ▸ view,.nil _⟩
  | cons pair tail ih =>
    obtain ⟨stage,site⟩ := pair
    have separate := plan_disjoint stage (belongs stage (List.mem_cons_self ..))
    have rest : ∀ a ∈ tail.map Prod.fst, a ∈ projectionStages ++ genericStages :=
      fun a h => belongs a (List.mem_cons_of_mem _ h)
    simp only [replaySites,Bool.and_eq_true,beq_iff_eq] at code
    obtain ⟨⟨⟨address,siteEven⟩,fragment⟩,tailCode⟩ := code
    have baseEven : c.cpu.pc.toNat % 2 = 0 := c.placed.even .wrapper
    have offEven : (BitVec.ofNat 64 (site+4)).toNat % 2 = 0 := by
      rw [BitVec.toNat_ofNat]
      omega
    have even : (c.cpu.pc+BitVec.ofNat 64 (site+4)).toNat % 2 = 0 := by
      rw [BitVec.toNat_add]
      omega
    cases a : stage.left.read first second work with
    | none => simp [runPlan,a] at calculated
    | some x =>
      cases b : stage.right.read first second work with
      | none => simp [runPlan,a,b] at calculated
      | some y =>
        have lv : operandValue (layout c.cpu) s.mem stage.left < modulus := by
          rw [view.read a]; exact read_canonical p q temps a
        have rv : operandValue (layout c.cpu) s.mem stage.right < modulus := by
          rw [view.read b]; exact read_canonical p q temps b
        obtain ⟨linked,next,effect⟩ := stage_run c stage atStart address fragment even separate.1 separate.2 lv rv
        have visible := effect.updates_view view (layout_valid c) a b
        have newTemps : WorkCanonical (fun i => if i = stage.output then some (stage.operation.residue x y) else work i) := by
          intro i n seen
          dsimp only at seen
          by_cases here : i = stage.output
          · rw [if_pos here] at seen
            rw [← Option.some.inj seen]
            exact stage.operation.residue_canonical x y
          · rw [if_neg here] at seen
            exact temps i n seen
        obtain ⟨out,rest,tailPath,traced,final,output,writes⟩ :=
          ih tailCode rest next visible newTemps (by simpa [runPlan,a,b] using calculated)
        have before : AtWrapper c.cpu s (site-argumentBytes stage) :=
          (show offset = site-argumentBytes stage by omega) ▸ atStart
        exact ⟨out,_,linked.append tailPath,.cons before rfl traced,final,output,.cons effect writes⟩

end Crypto.BlsG1AddAffine.RISCV64
