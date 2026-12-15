import Proofs.BlsG2Add.X86Child

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double (Pair residue residue_canonical)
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
      [((prepared stage s).rip, linkedCall (delta stage.callee) off, [⟨true,(prepared stage s).regs.get .rsp-8#64,8⟩])] ∧
    AtLeaf (layout c.cpu) stage (nestedEntry base stage off s) ∧
    (nestedEntry base stage off s).rip = calleeAddress base stage ∧
    (nestedEntry base stage off s).mem.readSize .q ((nestedEntry base stage off s).regs.get .rsp) = resume base off ∧
    LeafTrace (nestedEntry base stage off s) c.authority stage.callee body ∧
    events = before ++ body

theorem run_site {base : Val} (c : Invocation base) (stage : Stage) {off site : Nat} {s : Cpu}
    (atStart : AtWrapper c s off) (address : off + argumentBytes stage = site)
    (checked : checkFragment off (arguments stage) = true)
    (decoded : decodeAt site = some (linkedCall (delta stage.callee) site))
    (fits : site+5 ≤ byteLength selectedInstructions) (bound : site < 2^64)
    (calleeOK : canonical (calleeAddress base stage) = true) (returnOK : canonical (resume base site) = true)
    (fresh : stage.fresh)
    (left : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.left))
    (right : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.right)) :
    let out := outputState base stage site s
    ∃ trace, Path c.cpu c.authority s trace out ∧ StageWalk c stage site s trace ∧
      AtWrapper c out (site+5) ∧ StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem) ∧
      (out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15) := by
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
    ⟨(result.saved 0).trans ports.first,(result.saved 1).trans ports.second,(result.saved 2).trans ports.destination,result.stack⟩
  have info := argument_effect stage s atStart.ready.live
  have masks : entry.regs.get .r14 = s.regs.get .r14 ∧ entry.regs.get .r15 = s.regs.get .r15 := by
    change ((prepared stage s).regs.set .rsp ((prepared stage s).regs.get .rsp - 8#64)).get .r14 = _ ∧
      ((prepared stage s).regs.set .rsp ((prepared stage s).regs.get .rsp - 8#64)).get .r15 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide)]
    exact ⟨info.maskX,info.maskY⟩
  exact ⟨_, .localSegment before result.path, ⟨_, _, count, seen, ports, pc, returnLink, result.trace, rfl⟩,
    ⟨⟨result.ret.trans returnLink, pointers, StageEffect.keeps_placed c effect atStart.ready.placed, result.live⟩,
      StageEffect.keeps_pool c effect atStart.pool⟩, effect,
    ⟨(result.saved 4).trans masks.1,(result.saved 5).trans masks.2⟩⟩

def projectionSites : List (Stage × Nat) := sites.take projections.length
def genericSites : List (Stage × Nat) := sites.drop projections.length

def checkedSites : List (Stage × Nat) → Nat → Nat → Bool
  | [], off, finish => off == finish
  | (stage,site)::tail,off,finish =>
    (off + argumentBytes stage == site) && checkFragment off (arguments stage) &&
      decide (decodeAt site = some (linkedCall (delta stage.callee) site)) &&
      decide (site+5 ≤ byteLength selectedInstructions) && decide (site < 2^64) && decide stage.fresh && checkedSites tail (site+5) finish

theorem exact_sites : checkedSites projectionSites 26 200 = true ∧ checkedSites genericSites 672 1248 = true := by
  cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel
theorem same_stages : sites.map Prod.fst = projections ++ generic := by decide +kernel
theorem projections_plan : projectionSites.map Prod.fst = projections := by decide +kernel
theorem generic_plan : genericSites.map Prod.fst = generic := by decide +kernel
theorem same_calls : sites.map Prod.snd = x86Calls.take (projections.length + generic.length) := by decide +kernel

def WorkCanonical (work : Fin 11 → Option Pair) : Prop := ∀ i x, work i = some x → reduced x

private theorem read_canonical {first second : Fin 3 → Pair} {work : Fin 11 → Option Pair}
    (ip : ∀ i, reduced (first i)) (iq : ∀ i, reduced (second i)) (tmp : WorkCanonical work)
    {operand : Operand} {x : Pair} (read : operand.read first second work = some x) : reduced x := by
  cases operand with
  | first i => exact (Option.some.inj read) ▸ ip i
  | second i => exact (Option.some.inj read) ▸ iq i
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
    {s : Cpu} {offset endOffset : Nat} {first second : Fin 3 → Pair} {work result : Fin 11 → Option Pair}
    (checked : checkedSites plan offset endOffset = true) (subset : ∀ p ∈ plan, p ∈ sites)
    (atStart : AtWrapper c s offset) (view : View (layout c.cpu) (byteView s.mem) first second work)
    (firstCan : ∀ i, reduced (first i)) (secondCan : ∀ i, reduced (second i)) (temps : WorkCanonical work)
    (calculated : runPlan residue first second work (plan.map Prod.fst) = some result) :
    ∃ out trace, Path c.cpu c.authority s trace out ∧ StagesWalk c plan s trace out ∧
      AtWrapper c out endOffset ∧ View (layout c.cpu) (byteView out.mem) first second result ∧
      PlanExecution (layout c.cpu) (plan.map Prod.fst) (byteView s.mem) (byteView out.mem) ∧ WorkCanonical result ∧
      (out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15) := by
  induction plan generalizing s offset work with
  | nil =>
    have same : offset = endOffset := beq_iff_eq.mp checked
    have resultSame : work = result := Option.some.inj calculated
    exact ⟨s,[],.nil _,.nil _,same ▸ atStart,resultSame ▸ view,.nil _,resultSame ▸ temps,⟨rfl,rfl⟩⟩
  | cons pair tail ih =>
    obtain ⟨stage,site⟩ := pair
    simp only [checkedSites,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨address,fragment⟩,decoded⟩,fits⟩,bound⟩,fresh⟩,rest⟩ := checked
    have inSites : (stage,site) ∈ sites := subset _ (by simp)
    have inStages : stage ∈ projections ++ generic := by
      rw [← same_stages]
      exact List.mem_map.mpr ⟨(stage,site), inSites, rfl⟩
    have inCalls : site ∈ x86Calls := by
      apply List.mem_of_mem_take (i := projections.length + generic.length)
      rw [← same_calls]
      exact List.mem_map.mpr ⟨(stage,site), inSites, rfl⟩
    cases a : stage.left.read first second work with
    | none => simp [runPlan,a] at calculated
    | some x =>
      cases b : stage.right.read first second work with
      | none => simp [runPlan,a,b] at calculated
      | some y =>
        have l : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.left) :=
          (view.read a).symm ▸ read_canonical firstCan secondCan temps a
        have r : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.right) :=
          (view.read b).symm ▸ read_canonical firstCan secondCan temps b
        obtain ⟨head,arrive,localRun,next,effect,masks⟩ := run_site c stage atStart address fragment decoded fits bound
          (c.calleeCanonical _ inStages) (c.resumeCanonical _ inCalls) fresh l r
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
        obtain ⟨out,tailEvents,later,tailWalk,finish,display,writes,canonical,kept⟩ :=
          ih rest (fun q h => subset q (List.mem_cons_of_mem _ h)) next visible newTemps
            (by simpa [runPlan,a,b] using calculated)
        have sitePC : s.rip = base+BitVec.ofNat 64 (site-argumentBytes stage) := by
          have h : site-argumentBytes stage = offset := by omega
          rw [h]; exact atStart.ready.pc
        exact ⟨out,head++tailEvents,arrive.append later,
          .cons atStart.ready.pointers sitePC atStart.ready.live localRun tailWalk,finish,display,.cons effect writes,canonical,⟨kept.1.trans masks.1,kept.2.trans masks.2⟩⟩

end Crypto.BlsG2Add.X86_64
