import Proofs.X25519Invert.ARM64BoundaryFrame

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister writeWords_outside)
open Crypto.X25519.Add.ARM64 (readWords)

def bodyEnd (s : Arm64.State) := runLoop 254 (by decide) (runDecoded entry s)
def boundary (s : Arm64.State) := runDecoded finish (bodyEnd s)
def boundaryEvents (s : Arm64.State) :=
  (decodedEvents entry s ++ loopEvents 254 (by decide) (runDecoded entry s)) ++ decodedEvents finish (bodyEnd s)

def inputWords (s : Arm64.State) := readWords s.mem (s.readReg64 .x0)
def outputWords (s out : Arm64.State) := readWords out.mem (s.readReg64 .x1)

theorem finish_access {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (r : EntryRegions s) (trace : LinkedReplay base s events out) (grants : StackGrants out)
    (outPtr : out.readReg64 .x19 = s.readReg64 .x1) : FinishAccess out := by
  refine ⟨grants.aligned, ?_, ?_⟩
  · intro i
    rw [Nat.mul_comm]
    exact grants.accumulator i
  · intro i
    rw [outPtr, trace.canWrite_eq]
    exact caller_region_write s.mem _ r.targetValid r.targetWrite _ _ (by have := i.isLt; change _ ≤ 32; omega)

structure NativeResult (s out : Arm64.State) : Prop where
  value : EthLib.Base.ByteOrder.ofLE (outputWords s out).bytes = representative (inputWords s).bytes
  success : out.readReg64 .x0 = 0
  pc : out.pc = s.readReg64 .lr
  sp : out.sp = s.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

  outside : ∀ p, ¬(stackRegionOf s).Contains p → ¬(outputRegionOf s).Contains p → out.mem.cells p = s.mem.cells p

theorem native_inverts {base : BitVec 64} (s : Arm64.State) (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (image base).CodeLoaded s.mem) (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (exponentLoaded : (exponentImage base).CodeLoaded s.mem) (r : EntryRegions s) :
    ∃ out, LinkedReplay base s (boundaryEvents s) out ∧ NativeResult s out ∧ out = boundary s := by
  let head := runDecoded entry s
  let current := runLoop 254 (by decide) head
  have init := initial_initialize s r
  have entryPath := entry_trace s pc loaded live (initial_save s r) init
  obtain ⟨_, _, output, counter, _, headPC, _⟩ := entry_effect s (initial_save s r) init
  have start : head.pc = base + 0x38#64 := headPC.trans (congrArg (· + 0x38#64) pc)
  have headCode := entryPath.keeps_code loaded
  have headMul := entryPath.keeps_code mulLoaded
  have headExponent := entryPath.keeps_code exponentLoaded
  have headLive := entryPath.final_running
  have headGrants := entry_grants s r
  obtain ⟨savedInput, one⟩ := entry_value s r
  obtain ⟨_, _, inverse⟩ := loop_inverts head start counter headCode headMul headExponent headLive headGrants (entry_input_apart s r) one
  have res := loop_resources head 254 (by decide) start counter headCode headMul headExponent headLive headGrants
  obtain ⟨loopPath, exit⟩ := loop_trace head 254 (by decide) start counter headCode headMul headLive res
  have frame : BodyFrame head current := loop_frame head 254 (by decide) start counter headCode headMul headLive res
  have keep := loop_keeps_grants head 254 (by decide) start counter headCode headMul headLive headGrants res
  have ready := entryPath.append loopPath
  have dst : current.readReg64 .x19 = s.readReg64 .x1 := frame.destination.trans output
  have callerFrame := saved_frame s current r frame
  have access := finish_access r ready keep dst
  have currentLive := ready.final_running.trans live.symm
  have tailPath := return_trace s current exit (ready.keeps_code loaded) callerFrame access currentLive live
  obtain ⟨ret, sp, status, mem, registers⟩ := return_effect s current callerFrame access currentLive
  have value : outputWords s (runDecoded finish current) = accumulator current := by
    unfold outputWords
    rw [← dst, mem]
    exact read_store _ _ _
  have reference : EthLib.Base.ByteOrder.ofLE (outputWords s (runDecoded finish current)).bytes =
      representative (inputWords s).bytes := by
    rw [value, inputWords, ← savedInput]
    exact inverse
  have outside (p : BitVec 64) (stack : ¬(stackRegionOf s).Contains p) (output : ¬(outputRegionOf s).Contains p) :
      (runDecoded finish current).mem.cells p = s.mem.cells p := by
    rw [mem, dst, storeWords_eq, writeWords_outside _ _ _ _ _ (caller_outside_delta _ r.targetValid p output)]
    exact body_outside s current r frame stack
  have ok := loop_status head 254 (by decide) start counter headCode headMul headLive res
  have kept := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0) finish current (by decide +kernel)
  have success := (kept.regs 0#5 (by decide)).trans ok
  exact ⟨runDecoded finish current, ready.append tailPath,
    ⟨reference, success, ret, sp, status.trans live, registers, outside⟩, rfl⟩

end Crypto.X25519.Invert.ARM64
