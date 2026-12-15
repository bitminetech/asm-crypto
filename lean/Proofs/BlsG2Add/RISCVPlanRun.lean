import Proofs.BlsG2Add.RISCVRunSite
import Proofs.BlsG2Add.RISCVDecode

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsG2Double (Pair residue residue_canonical)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.RISCV64.SailPort (evenAddress_add)

def WorkCanonical (work : Fin 11 → Option Pair) : Prop := ∀ i x, work i = some x → reduced x

private theorem read_canonical {first second : Fin 3 → Pair} {work : Fin 11 → Option Pair}
    (ip : ∀ i, reduced (first i)) (iq : ∀ i, reduced (second i)) (tmp : WorkCanonical work)
    {operand : Operand} {x : Pair} (read : operand.read first second work = some x) : reduced x := by
  cases operand with
  | first i => exact (Option.some.inj read) ▸ ip i
  | second i => exact (Option.some.inj read) ▸ iq i
  | temporary i => exact tmp i x read

def projectionSites : List (Stage × Nat) := sites.take projections.length
def genericSites : List (Stage × Nat) := sites.drop projections.length

def checkedSites : List (Stage × Nat) → Nat → Nat → Bool
  | [], start, finish => start == finish
  | (stage,site)::tail,start,finish => start+argumentBytes stage == site && site % 2 == 0 &&
      checkFragment riscvInstructions start (transfer stage site) && decide stage.fresh && checkedSites tail (site+4) finish

theorem exact_sites : checkedSites projectionSites 62 150 = true ∧ checkedSites genericSites 242 450 = true := by decide +kernel

theorem exact_plan : projectionSites.map Prod.fst = projections ∧ genericSites.map Prod.fst = generic := by decide +kernel

inductive StagesWalk {base : Addr} (c : Invocation base) :
    List (Stage × Nat) → CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : StagesWalk c [] s [] s
  | cons {stage : Stage} {site : Nat} {left : List (Stage × Nat)} {s out : CPU}
      {front rest : List (List Access)}
      (atStart : AtWrapper c.cpu s (site-argumentBytes stage))
      {next : CPU}
      (head : StageWalk c stage site s front)
      (walk : StagesWalk c left next rest out) :
      StagesWalk c ((stage,site)::left) s (front ++ rest) out

theorem run_plan {base : Addr} (c : Invocation base) {plan : List (Stage × Nat)}
    {s : CPU} {offset finish : Nat} {first second : Fin 3 → Pair}
    {work result : Fin 11 → Option Pair}
    (code : checkedSites plan offset finish = true) (atStart : AtWrapper c.cpu s offset)
    (view : View (layout c.cpu) s.mem first second work)
    (firstCan : ∀ i, reduced (first i)) (secondCan : ∀ i, reduced (second i)) (temps : WorkCanonical work)
    (calculated : runPlan residue first second work (plan.map Prod.fst) = some result) :
    ∃ out trace, Path c.cpu s trace out ∧ StagesWalk c plan s trace out ∧ AtWrapper c.cpu out finish ∧
      View (layout c.cpu) out.mem first second result ∧
      PlanExecution (layout c.cpu) (plan.map Prod.fst) s.mem out.mem ∧ WorkCanonical result ∧
      (out.reg 20 = s.reg 20 ∧ out.reg 21 = s.reg 21) := by
  induction plan generalizing s offset work with
  | nil =>
    have same : offset = finish := beq_iff_eq.mp code
    have resultSame : work = result := Option.some.inj calculated
    exact ⟨s,[],.nil _,.nil _,same ▸ atStart,resultSame ▸ view,.nil _,resultSame ▸ temps,⟨rfl,rfl⟩⟩
  | cons pair tail ih =>
    obtain ⟨stage,site⟩ := pair
    simp only [checkedSites,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at code
    obtain ⟨⟨⟨⟨address,siteEven⟩,fragment⟩,fresh⟩,tailCode⟩ := code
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
        have lv : reduced (operandValue (layout c.cpu) s.mem stage.left) := by
          rw [view.read a]; exact read_canonical firstCan secondCan temps a
        have rv : reduced (operandValue (layout c.cpu) s.mem stage.right) := by
          rw [view.read b]; exact read_canonical firstCan secondCan temps b
        obtain ⟨_,_,linked,stageTrace,next,effect,masks⟩ := stage_run c stage atStart address fragment even fresh lv rv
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
        obtain ⟨out,rest,tailPath,traced,final,output,writes,workCan,kept⟩ :=
          ih tailCode next visible newTemps (by simpa [runPlan,a,b] using calculated)
        have before : AtWrapper c.cpu s (site-argumentBytes stage) :=
          (show offset = site-argumentBytes stage by omega) ▸ atStart
        exact ⟨out,_,linked.append tailPath,.cons before stageTrace traced,final,output,.cons effect writes,workCan,⟨kept.1.trans masks.1,kept.2.trans masks.2⟩⟩

end Crypto.BlsG2Add.RISCV64
