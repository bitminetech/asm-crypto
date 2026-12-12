import Proofs.KzgFrPow.ARMStarted

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def significant (s : State) : Nat := rounds (exponentAt s).value 256

def scanned (s : State) : State := scanFor (exponentAt s) 256 (initialized s)

structure Scanned {base : Word} (c : Invocation base) where
  assignments : ∃ observations, LinkedExecution (imageAt base) c.cpu observations (scanned c.cpu)
  state : RoundState base (exponentAt c.cpu) (scanned c.cpu)
  site : (scanned c.cpu).pc = base + (if significant c.cpu = 0 then 0xc8#64 else 0x7c#64)
  counter : 0 < significant c.cpu →
    (scanned c.cpu).readReg64 .x21 = BitVec.ofNat 64 (significant c.cpu - 1)
  stack : (scanned c.cpu).sp = powerLocals c.cpu
  destination : (scanned c.cpu).readReg64 .x19 = c.cpu.readReg64 .x2
  memory : (scanned c.cpu).mem = (initialized c.cpu).mem
  accumulator : readLimbs (scanned c.cpu).mem (slot (scanned c.cpu) 0).base = oneWords
  input : readLimbs (scanned c.cpu).mem (slot (scanned c.cpu) 32).base =
    readLimbs c.cpu.mem (baseRegion c.cpu).base

theorem Invocation.scanResult {base : Word} (c : Invocation base) : Nonempty (Scanned c) := by
  let start := initialized c.cpu
  have init := initialization_result c.cpu c.initialGrants
  have ready := c.started
  have pc : start.pc = base + 0x60#64 := init.1.trans (congrArg (· + 0x60#64) c.pc)
  have seek := scan_for (exponentAt c.cpu) start 255 (by decide) pc ready.code ready.exponent ready.live init.2.2.2.1
  have rules := ready.keep seek.frame
  obtain ⟨events, entry⟩ := c.startedPath
  have stack : (scanned c.cpu).sp = start.sp := seek.frame.stack
  have memory : (scanned c.cpu).mem = start.mem := seek.frame.memory
  have values := c.startedValues
  refine ⟨⟨⟨events ++ _, entry.append seek.path⟩, rules, seek.location, seek.counter,
    stack.trans init.2.1, seek.frame.pointer.trans init.2.2.2.2.1, memory, ?_, ?_⟩⟩
  · simpa only [slot, activeScratch, stack, memory] using values.1
  · simpa only [slot, activeScratch, stack, memory] using values.2

end Crypto.Kzg.FrPow.ARM64
