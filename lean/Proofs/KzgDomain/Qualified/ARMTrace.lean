import Proofs.KzgDomain.Qualified.ARMInvocation
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events frameEnterEvents
  enter_code enteredState)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.ChaCha20.ARM64 (execute)

def straightObs (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

def rootsWrapperTrace (base sp : Word) : List InstructionObservation :=
  frameEnterEvents base sp 96 ++
    [straightObs (base + 0x1c#64) (sp - 96#64), straightObs (base + 0x20#64) (sp - 96#64),
     straightObs (base + 0x24#64) (sp - 96#64),
     ⟨base + 0x28#64, rootsBase base, sp - 96#64, sp - 96#64, []⟩]

def reversalWrapperTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 0x2c#64) sp, straightObs (base + 0x30#64) sp, straightObs (base + 0x34#64) sp,
    ⟨base + 0x38#64, reversalBase base, sp, sp, []⟩]

private theorem roots_args_trace (s : State) :
    decodedEvents [mov .x19 .x0, mov .x1 .x0, inputPointer .x0 arm64RootsOrderDelta 36] s =
      [straightObs s.pc s.sp, straightObs (s.pc + 4#64) s.sp, straightObs (s.pc + 8#64) s.sp] := by
  have advance : (s.pc + 4#64) + 4#64 = s.pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  change [straightObs s.pc s.sp, straightObs (s.pc + 4#64) s.sp,
    straightObs ((s.pc + 4#64) + 4#64) s.sp] = _
  rw [advance]

private theorem reversal_args_trace (s : State) :
    decodedEvents prepareReversal s =
      [straightObs s.pc s.sp, straightObs (s.pc + 4#64) s.sp, straightObs (s.pc + 8#64) s.sp] := by
  have advance : (s.pc + 4#64) + 4#64 = s.pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  change [straightObs s.pc s.sp, straightObs (s.pc + 4#64) s.sp,
    straightObs ((s.pc + 4#64) + 4#64) s.sp] = _
  rw [advance]

private theorem root_call_trace {base : Word} {s : State} (site : s.pc = base + 0x28#64) :
    instructionObservation rootsCall s = ⟨base + 0x28#64, rootsBase base, s.sp, s.sp, []⟩ := by
  simp only [instructionObservation]
  change InstructionObservation.mk s.pc (execute rootsCall s).pc s.sp (execute rootsCall s).sp [] = _
  rw [roots_edge site, site]
  rfl

private theorem reversal_call_trace {base : Word} {s : State} (site : s.pc = base + 0x38#64) :
    instructionObservation reversalCall s = ⟨base + 0x38#64, reversalBase base, s.sp, s.sp, []⟩ := by
  simp only [instructionObservation]
  change InstructionObservation.mk s.pc (execute reversalCall s).pc s.sp (execute reversalCall s).sp [] = _
  rw [reversal_edge site, site]
  rfl

theorem roots_trace_exact {base : Word} {s : State} (pc : s.pc = base) (grants : SaveGrants s) :
    decodedEvents prepareRoots s ++ [instructionObservation rootsCall (readyRoots s)] =
      rootsWrapperTrace base s.sp := by
  have site : (readyRoots s).pc = base + 0x28#64 := by change s.pc + 0x28#64 = _; rw [pc]
  have save : decodedEvents (Crypto.HMACSHA256.ARM64.saveCode 96) s = frameEnterEvents s.pc s.sp 96 :=
    save_code_events s 96#64 grants.aligned grants.saveAligned grants.writes
  have enter : runDecoded (Crypto.HMACSHA256.ARM64.saveCode 96) s = enteredState s 96 :=
    enter_code s 96#64 grants.aligned grants.saveAligned grants.writes
  rw [prepareRoots, decodedEvents_append, save, enter, roots_args_trace, root_call_trace site]
  have stack := (ready_roots_registers s).1
  change (readyRoots s).sp = s.sp - 96#64 at stack
  simp [enteredState, rootsWrapperTrace, pc, stack, BitVec.add_assoc]

theorem reversal_trace_exact {base : Word} {s : State} (pc : s.pc = base + 0x2c#64) :
    decodedEvents prepareReversal s ++ [instructionObservation reversalCall (readyReversal s)] =
      reversalWrapperTrace base s.sp := by
  have site : (readyReversal s).pc = base + 0x38#64 := by
    change s.pc + 12#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [reversal_args_trace, reversal_call_trace site, (ready_reversal_registers s).1, pc]
  simp [reversalWrapperTrace, BitVec.add_assoc]

end Crypto.Kzg.Domain.Qualified.ARM64
