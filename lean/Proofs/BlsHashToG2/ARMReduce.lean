import Proofs.BlsHashToG2.ARMScan
import Proofs.BlsHashToG2.Zero

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add instructionObservation InstructionObservation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem decodedEvents decodedEvents_append)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double.ARM64 (compare)

open Crypto.BlsG2Compress.ARM64 (observation scanPairs pairEvents pairWords)
def scanned (s : State) := runDecoded scan s

structure ScanFacts (s t : State) : Prop where
  reduced : t.readReg64 .x9 = ((readWords s.mem (s.readReg64 .x23 + 1608#64)).orReduce |||
    (readWords s.mem (s.readReg64 .x23 + 1656#64)).orReduce)
  input : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x22 = s.readReg64 .x22
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 80#64
  live : t.status = s.status
  reserved : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  flags : t.fpsr = s.fpsr
  thread : t.tpidrEl0 = s.tpidrEl0

theorem scan_effect (s : State) (read : ∀ i : Fin 12, s.mem.canRead
      (s.readReg64 .x23 + 1608#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true) :
    ScanFacts s (scanned s) ∧ decodedEvents scan s =
      [observation s.pc s.sp [], observation (s.pc + 4#64) s.sp []] ++
      pairEvents (s.pc + 8#64) s.sp (s.readReg64 .x23 + 1608#64) 6 := by
  have ⟨setup, setupTrace⟩ := scan_setup s
  let start := runDecoded scanSetup s
  have reads (i : Nat) (fit : i < 2*6) :
      start.mem.canRead (start.readReg64 .x12 + BitVec.ofNat 64 (8 * i)) 8 = true := by
    rw [setup.memory, setup.pointer]
    exact read ⟨i, fit⟩
  have ⟨pairs, trace⟩ := scan_pairs 6 start reads
  have split : scan = scanSetup ++ scanPairs 6 := rfl
  unfold scanned
  rw [split, run_append, decodedEvents_append, setupTrace, trace, setup.pc, setup.stack, setup.pointer]
  refine ⟨⟨?_, pairs.input.trans setup.input, pairs.output.trans setup.output,
    pairs.stack.trans setup.stack, pairs.memory.trans setup.memory, ?_, pairs.live.trans setup.live,
    pairs.reserved.trans setup.reserved, pairs.vectors.trans setup.vectors,
    pairs.flags.trans setup.flags, pairs.thread.trans setup.thread⟩, rfl⟩
  · rw [pairs.reduced, setup.memory, setup.pointer, setup.reduced]
    simp [pairWords, readWords, Words.orReduce, BitVec.add_assoc, BitVec.or_assoc]
  · rw [pairs.pc, setup.pc, BitVec.add_assoc]
    rfl


theorem ScanFacts.value {s t : State} {l : Layout} (h : ScanFacts s t)
    (work : s.readReg64 .x23 = l.work.base) : t.readReg64 .x9 = zWord s.mem l.temp := by
  rw [h.reduced,work,zWord,Layout.temp,BitVec.add_assoc,BitVec.add_assoc]
  rfl

#print axioms scan_effect
#print axioms ScanFacts.value

end Crypto.BlsHashToG2.ARM64
