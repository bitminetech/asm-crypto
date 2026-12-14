import Proofs.BlsG2Double.X86Child

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG2Double.X86_64

variable [profile : FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp6Mul (reduced)
open Crypto.X86_64 (savedReg)
open Crypto.Keccak256 (byteLength)

def outputState (base : Val) (stage : Stage) (site : Nat) (s : Cpu) :=
  childOutput base stage (nestedEntry base stage site s)

structure StageWalk {base : Val} (c : Invocation base) (stage : Stage) (off : Nat)
    (s : Cpu) (events : List Event) : Prop where
  fragments : ∃ before body,
    before.length = (arguments stage).length+1 ∧
    before = wrapperEvents (arguments stage) s ++
      [((prepared stage s).rip, call stage off hasADX, [⟨true,(prepared stage s).regs.get .rsp-8#64,8⟩])] ∧
    AtLeaf (layout c.cpu) stage (nestedEntry base stage off s) ∧
    (nestedEntry base stage off s).rip = calleeAddress base stage ∧
    (nestedEntry base stage off s).mem.readSize .q ((nestedEntry base stage off s).regs.get .rsp) = resume base off ∧
    LeafTrace (nestedEntry base stage off s) c.authority (callee stage) body ∧
    events = before ++ body

theorem run_site {base : Val} (c : Invocation base) (stage : Stage) {off site : Nat} {s : Cpu}
    (atStart : AtWrapper c s off) (address : off + argumentBytes stage = site)
    (checked : checkFragment off (arguments stage) = true)
    (decoded : instructionAt site = some (call stage site hasADX))
    (fits : site+5 ≤ byteLength wrapperBytes) (bound : site < 2^64)
    (calleeOK : canonical (calleeAddress base stage) = true) (returnOK : canonical (resume base site) = true)
    (fresh : stage.fresh)
    (left : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.left))
    (right : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.right)) :
    let out := outputState base stage site s
    ∃ trace, Path c.cpu c.authority s trace out ∧ StageWalk c stage site s trace ∧
      AtWrapper c out (site+5) ∧ StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem) := by
  let entry := nestedEntry base stage site s
  let out := outputState base stage site s
  obtain ⟨prefixTrace, head, count, seen, ports, maps, live, pc, mem⟩ :=
    enter_call c stage atStart.ready address checked decoded fits bound calleeOK
  have returnLink : entry.mem.readSize .q (entry.regs.get .rsp) = resume base site := by
    rw [ports.stack, ← call_base, mem]
    exact readSize_writeSize_q _ _ _
  have safe : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true := by
    rw [returnLink]; exact returnOK
  have changed : Context base entry :=
    atStart.pool.frame c (fun op p h => call_outside c mem p (fun atFrame => c.stackArithmetic op p ⟨spill_inside c p atFrame, h⟩))
  obtain ⟨events, result⟩ := run_child c stage maps changed ⟨ports, pc, safe, live⟩ fresh
    (by rw [call_operand c mem]; exact left) (by rw [call_operand c mem]; exact right)
  have effect : StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem) := by
    refine ⟨?_, ?_⟩
    · change temporaryValue (layout c.cpu) (byteView (childOutput base stage entry).mem) stage.output = _
      rw [result.effect.output, call_operand c mem, call_operand c mem]
    · intro p spill work
      exact (result.effect.frame p spill work).trans (call_outside c mem p spill)
  have before : LinkedReplay (family c.cpu.rip) c.authority s prefixTrace entry := by rw [c.pc]; exact head
  have pointers : Pointers (layout c.cpu) out :=
    ⟨(result.saved 1).trans ports.source, (result.saved 0).trans ports.destination, result.stack⟩
  exact ⟨_, .localSegment before result.path, ⟨_, _, count, seen, ports, pc, returnLink, result.trace, rfl⟩,
    ⟨⟨result.ret.trans returnLink, pointers, StageEffect.keeps_placed c effect atStart.ready.placed, result.live⟩,
      StageEffect.keeps_pool c effect atStart.pool⟩, effect⟩

def checkedSites : List (Stage × Nat) → Nat → Bool
  | [], off => off == zeroOffset
  | (stage, site) :: tail, off =>
    (off + argumentBytes stage == site) && checkFragment off (arguments stage) &&
      decide (instructionAt site = some (call stage site hasADX)) &&
      decide (site+5 ≤ byteLength wrapperBytes) && decide (site < 2^64) && checkedSites tail (site+5)

theorem full_sites : checkedSites sites 23 = true := by rcases profile with ⟨_|_⟩ <;> decide +kernel

theorem same_stages : sites.map Prod.fst = stages := by rcases profile with ⟨_|_⟩ <;> decide +kernel

theorem same_calls : sites.map Prod.snd = selectedCalls := by rcases profile with ⟨_|_⟩ <;> decide +kernel

def WorkCanonical (work : Fin 5 → Option Pair) : Prop := ∀ i x, work i = some x → reduced x

private theorem read_canonical {input : Fin 3 → Pair} {work : Fin 5 → Option Pair}
    (ip : ∀ i, reduced (input i)) (tmp : WorkCanonical work)
    {operand : BlsG2Double.Operand} {x : Pair} (read : operand.read input work = some x) : reduced x := by
  cases operand with
  | input i => exact (Option.some.inj read) ▸ ip i
  | temporary i => exact tmp i x read

inductive StagesWalk {base : Val} (c : Invocation base) :
    List (Stage × Nat) → Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : StagesWalk c [] s [] s
  | cons {stage : Stage} {site : Nat} {rest : List (Stage × Nat)} {s out : Cpu} {front tail : List Event}
      (location : Pointers (layout c.cpu) s)
      (entry : s.rip = base+BitVec.ofNat 64 (site-argumentBytes stage))
      (live : s.ms = none)
      (step : StageWalk c stage site s front)
      (next : StagesWalk c rest (outputState base stage site s) tail out) :
      StagesWalk c ((stage,site)::rest) s (front++tail) out

theorem run_plan {base : Val} (c : Invocation base) {plan : List (Stage × Nat)}
    {s : Cpu} {offset : Nat} {input : Fin 3 → Pair} {work result : Fin 5 → Option Pair}
    (checked : checkedSites plan offset = true) (subset : ∀ p ∈ plan, p ∈ sites)
    (atStart : AtWrapper c s offset) (view : View (layout c.cpu) (byteView s.mem) input work)
    (canonical : ∀ i, reduced (input i)) (temps : WorkCanonical work)
    (calculated : runPlan residue input work (plan.map Prod.fst) = some result) :
    ∃ out trace, Path c.cpu c.authority s trace out ∧ StagesWalk c plan s trace out ∧
      AtWrapper c out zeroOffset ∧ View (layout c.cpu) (byteView out.mem) input result ∧
      PlanExecution (layout c.cpu) (plan.map Prod.fst) (byteView s.mem) (byteView out.mem) := by
  induction plan generalizing s offset work with
  | nil =>
    have same : offset = zeroOffset := beq_iff_eq.mp checked
    have resultSame : work = result := Option.some.inj calculated
    exact ⟨s,[],.nil _,.nil _,same ▸ atStart,resultSame ▸ view,.nil _⟩
  | cons pair tail ih =>
    obtain ⟨stage,site⟩ := pair
    simp only [checkedSites,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨address,fragment⟩,decoded⟩,fits⟩,bound⟩,rest⟩ := checked
    have inSites : (stage,site) ∈ sites := subset _ (by simp)
    have inStages : stage ∈ stages := by
      rw [← same_stages]
      exact List.mem_map.mpr ⟨(stage,site), inSites, rfl⟩
    have inCalls : site ∈ selectedCalls := by
      rw [← same_calls]
      exact List.mem_map.mpr ⟨(stage,site), inSites, rfl⟩
    cases a : stage.left.read input work with
    | none => simp [runPlan,a] at calculated
    | some x =>
      cases b : stage.right.read input work with
      | none => simp [runPlan,a,b] at calculated
      | some y =>
        have l : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.left) :=
          (view.read a).symm ▸ read_canonical canonical temps a
        have r : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.right) :=
          (view.read b).symm ▸ read_canonical canonical temps b
        obtain ⟨head,arrive,localRun,next,effect⟩ := run_site c stage atStart address fragment decoded fits bound
          (c.calleeCanonical _ inStages) (c.resumeCanonical _ inCalls) (plan_fresh stage inStages) l r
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
        obtain ⟨out,tailEvents,later,tailWalk,finish,display,writes⟩ :=
          ih rest (fun q h => subset q (List.mem_cons_of_mem _ h)) next visible newTemps
            (by simpa [runPlan,a,b] using calculated)
        have sitePC : s.rip = base+BitVec.ofNat 64 (site-argumentBytes stage) := by
          have h : site-argumentBytes stage = offset := by omega
          rw [h]; exact atStart.ready.pc
        exact ⟨out,head++tailEvents,arrive.append later,
          .cons atStart.ready.pointers sitePC atStart.ready.live localRun tailWalk,finish,display,.cons effect writes⟩

end Crypto.BlsG2Double.X86_64
