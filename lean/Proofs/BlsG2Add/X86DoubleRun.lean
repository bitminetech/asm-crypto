import Proofs.BlsG2Add.X86Doubling
import Proofs.BlsG2Add.X86Square

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Add.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion pointValue readPoint)
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Mul.X86_64 (restrict restriction_subset Subset permits_weaken field_weaken modular_weaken multiply_weaken)

private theorem addition_weaken {a b : Authority} (rights : Subset a b) {start s t : Cpu} {events : List Event}
    (run : BlsFp2Add.X86_64.Path start a s events t) : BlsFp2Add.X86_64.Path start b s events t := by
  induction run with
  | nil => exact .nil _
  | segment image head _ ih => exact .segment image (modular_weaken rights head) ih
  | call high live fetched loc target perms _ ih => exact .call high live fetched loc target (permits_weaken rights perms) ih

private theorem subtraction_weaken {a b : Authority} (rights : Subset a b) {start s t : Cpu} {events : List Event}
    (run : BlsFp2Sub.X86_64.Path start a s events t) : BlsFp2Sub.X86_64.Path start b s events t := by
  induction run with
  | nil => exact .nil _
  | segment image head _ ih => exact .segment image (field_weaken rights head) ih
  | call high live fetched loc target perms _ ih => exact .call high live fetched loc target (permits_weaken rights perms) ih

private theorem segment_weaken {a b : Authority} (rights : Subset a b) {base : Val} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (BlsG2Double.X86_64.family base) a s events t) :
    LinkedReplay (BlsG2Double.X86_64.family base) b s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed perms _ ih => exact .step live fetched form observed (permits_weaken rights perms) ih

private theorem double_transport {a b : Authority} (rights : Subset a b)
    {start anchor s t : Cpu} (same : start.rip = anchor.rip) {events : List Event}
    (path : BlsG2Double.X86_64.Path start a s events t) : BlsG2Double.X86_64.Path anchor b s events t := by
  induction path with
  | nil => exact .nil _
  | localSegment front _ ih =>
    exact .localSegment (same ▸ segment_weaken rights front) ih
  | multiply located front _ ih =>
    exact .multiply (by simpa only [BlsG2Double.X86_64.anchor,same] using located) (multiply_weaken rights front) ih
  | addition located front _ ih =>
    exact .addition (by simpa only [BlsG2Double.X86_64.anchor,same] using located) (addition_weaken rights front) ih
  | subtract located front _ ih =>
    exact .subtract (by simpa only [BlsG2Double.X86_64.anchor,same] using located) (subtraction_weaken rights front) ih
  | square located front _ ih =>
    exact .square (by simpa only [BlsG2Double.X86_64.anchor,same] using located) (square_weaken rights front) ih

structure DoubleDone {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = base+1260#64
  stack : t.regs.get .rsp = (layout c.cpu).work
  saved : ∀ j : Fin 6, t.regs.get (savedReg j) = s.regs.get (savedReg j)
  live : t.ms = none
  value : pointValue (byteView t.mem) (layout c.cpu).work =
    BlsG2Double.reference (readPoint (byteView s.mem) (layout c.cpu).first)
  frame : ∀ p, ¬(slice (stackRegion c.cpu) 576 760).Contains p →
    ¬(pointRegion (layout c.cpu).work).Contains p → t.mem.read p = s.mem.read p

theorem run_double {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    ∃ t events, BlsG2Double.X86_64.Path (doubleAnchor c.cpu) c.authority s events t ∧ DoubleDone c s t ∧
      ∃ (child : BlsG2Double.X86_64.Invocation (base+BitVec.ofInt 64 x86DoubleDelta)),
        child.cpu = s ∧ BlsG2Double.X86_64.Transcript child t events := by
  obtain ⟨child, origin, authority⟩ := double_invocation c entry
  subst s
  obtain ⟨t, events, run, transcript, effect⟩ := BlsG2Double.X86_64.serial child
  have rights : Subset child.authority c.authority := by
    rw [authority]
    exact restriction_subset _ _
  have anchor : child.cpu.rip = (doubleAnchor c.cpu).rip := by
    rw [entry.pc,doubleAnchor,c.pc]
  have stack : t.regs.get .rsp = (layout c.cpu).work := by
    rw [effect.caller.stack, entry.stack, BitVec.sub_add_cancel]
  have value := effect.value
  change pointValue (byteView t.mem) (child.cpu.regs.get .rdi) =
    BlsG2Double.reference (readPoint (byteView child.cpu.mem) (child.cpu.regs.get .rsi)) at value
  rw [entry.output, entry.input] at value
  refine ⟨t, events, double_transport rights anchor run,
    ⟨effect.caller.pc.trans entry.link,stack,effect.caller.saved,effect.caller.live,value,?_⟩,child,rfl,transcript⟩
  intro p notStack notOutput
  apply effect.outside p
  · rwa [nested_double_stack c entry]
  · change ¬(pointRegion (child.cpu.regs.get .rdi)).Contains p
    rwa [entry.output]

end Crypto.BlsG2Add.X86_64
