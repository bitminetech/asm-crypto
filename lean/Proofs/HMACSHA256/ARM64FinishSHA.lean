import Proofs.HMACSHA256.FinishProfileCalls
import Proofs.ARM64.SHABorrowedReplay
import Proofs.ARM64.SHALocality
import Proofs.HMACSHA256.ARM64FinishResources

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference
open Crypto.Baseline (Authority)
open Crypto.ARM64.CallFrame (State)
open Crypto.ARM64.SHA (isSimdPure localInstruction)

set_option maxRecDepth 8192

def finishSHALower (fast : Bool) : Nat := if fast then 128 else 416

def finishSHAStart (fast : Bool) (s : Arm64.State) : Addr := s.sp - BitVec.ofNat 64 (finishSHALower fast)

def FinishSHAEntry (fast : Bool) (base : Addr) (s : Arm64.State) (message : ByteList)
    (extent : Nat) (authority : Authority) : Prop :=
  if fast then Crypto.ARM64.SHA.CallerEntry base s message extent authority
  else CallerEntry base s message extent

def FinishSHAExecution (fast : Bool) (base : Addr) (s out : State) (message : ByteList)
    (trace : List InstructionObservation) : Prop :=
  if fast then
    ∃ events, Crypto.ARM64.SHA.runFramed base events.length s = some (out, events) ∧
      Crypto.ARM64.SHA.ObservedSteps base s.cpu out.cpu events true ∧
      trace = events.map Crypto.ARM64.SHA.Event.observation
  else ShaCallResult base s.cpu out.cpu message trace ∧ out.fpcr = s.fpcr

structure FinishSHAResult (fast : Bool) (s out : State) (message : ByteList) : Prop where
  link : out.cpu.pc = s.cpu.readReg64 .lr
  live : out.cpu.status = .Running
  sp : out.cpu.sp = s.cpu.sp
  status : out.cpu.readReg64 .x0 = 0#64
  fpcr : out.fpcr = s.fpcr
  saved : nonvolatile out.cpu = nonvolatile s.cpu
  vectors : Crypto.ARM64.SHA.PreservedVectors s.cpu out.cpu
  fpsr : out.cpu.fpsr = s.cpu.fpsr
  tls : out.cpu.tpidrEl0 = s.cpu.tpidrEl0
  digest : memoryBytes32 out.cpu.mem (s.cpu.readReg64 .x1) = (sha256 message).2.map UInt8.toBitVec
  frame : ∀ p, finishSHALower fast ≤ (p - finishSHAStart fast s.cpu).toNat →
    32 ≤ (p - s.cpu.readReg64 .x1).toNat → out.cpu.mem.cells p = s.cpu.mem.cells p
  grants : GrantsPreserved s.cpu.mem out.cpu.mem

private theorem simd_store_readable (size : Arm64.SimdMemSize) (read : BitVec 5 → BitVec 128)
    (n : Nat) (dest : BitVec 5) (addr p : BitVec 64) (m : Arm64.Memory)
    (bytes : Nat) (valid : m.canRead p bytes = true) :
    (Arm64.simdStoreRegs size read n dest addr m).canRead p bytes = true := by
  induction n generalizing dest addr m with
  | zero => exact valid
  | succ n ih =>
    rw [Arm64.simdStoreRegs]
    apply ih
    cases size <;> simp only [Arm64.Memory.writeSimdSized]
    all_goals first
      | exact valid
      | exact canRead_write8 _ _ _ _ _ valid
      | exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ valid)
      | exact canRead_write32 _ _ _ _ _ valid
      | exact canRead_write64 _ _ _ _ _ valid
      | exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ valid)

private theorem simd_load_mem (size : Arm64.SimdMemSize) (m : Arm64.Memory) (n : Nat)
    (r : BitVec 5) (addr : BitVec 64) (s : Arm64.State) :
    (Arm64.simdLoadRegs size m n r addr s).mem = s.mem := by
  induction n generalizing r addr s with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.simdLoadRegs, ih]
    rfl

private theorem setMem_simd_result (s : Arm64.State) (m : Arm64.Memory) (d : BitVec 5)
    (r : Except String (BitVec 128)) :
    Arm64.applySimdResult (s.setMem m) d r = (Arm64.applySimdResult s d r).setMem m := by
  cases r <;> rfl

private theorem pure_simd_setMem (i : Arm64.Instr) (pure_ : isSimdPure i = true)
    (s : Arm64.State) (m : Arm64.Memory) :
    Arm64.execInstWithSvc Arm64.noSyscalls i (s.setMem m) =
      (Arm64.execInstWithSvc Arm64.noSyscalls i s).setMem m := by
  cases i <;> simp only [isSimdPure, Bool.false_eq_true] at pure_
  case cryptoSha2Reg => exact setMem_simd_result _ _ _ _
  case cryptoSha3Reg => exact setMem_simd_result _ _ _ _
  case simdThreeSame q u size rm opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at pure_
    obtain ⟨⟨⟨hq,hu⟩,hs⟩,h⟩ := pure_
    have hu' : u = false := by cases u <;> simp_all
    subst q u size
    rcases h with h | h
    · subst opcode; rfl
    · subst opcode; rfl
  case simdTwoRegMisc q u size opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq] at pure_
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := pure_
    rfl

private theorem pure_simd_memory (i : Arm64.Instr) (pure_ : isSimdPure i = true) (s : Arm64.State) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem = s.mem := by
  have h := congrArg Arm64.State.mem (pure_simd_setMem i pure_ s s.mem)
  simpa only [Crypto.ARM64.Imported.locality_setMem_self, Crypto.ARM64.Imported.locality_mem_setMem] using h

private theorem native_readable (i : Arm64.Instr) (local_ : Crypto.ARM64.SHA.localInstruction i = true)
    (s : Arm64.State) (p : Addr) (n : Nat) (ok : s.mem.canRead p n = true) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem.canRead p n = true := by
  by_cases pure_ : Crypto.ARM64.SHA.isSimdPure i = true
  · rw [pure_simd_memory i pure_ s]
    exact ok
  cases i <;> simp only [Crypto.ARM64.SHA.localInstruction, Bool.false_eq_true,
    Crypto.ARM64.SHA.isSimdPure, not_true_eq_false] at local_ pure_
  case neg.simdLdSt1Multi load q sz count rn post rm dest =>
    simp only [Arm64.execInstWithSvc]
    repeat' split
    all_goals simp only [Arm64.State.advancePC, Arm64.State.setStatus, Arm64.State.setMem,
      Arm64.State.writeReg64, simd_load_mem]
    all_goals first | exact ok | exact simd_store_readable _ _ _ _ _ _ _ _ ok
  all_goals first
    | exact local_readable _ _ _ _ rfl ok
    | exact False.elim (pure_ local_)

private theorem native_grants {base : Addr} {s out : Arm64.State} {trace returned}
    (run : Crypto.ARM64.SHA.ObservedSteps base s out trace returned) : GrantsPreserved s.mem out.mem := by
  have grants (i : Arm64.Instr) (t : Arm64.State) (supported : Crypto.ARM64.SHA.localInstruction i = true) :
      GrantsPreserved t.mem ((Crypto.ARM64.SHA.program base).evalInst i t).mem := by
    have evaluated : (Crypto.ARM64.SHA.program base).evalInst i t =
        Arm64.execInstWithSvc Arm64.noSyscalls i t := by
      cases i <;> simp only [localInstruction, isSimdPure, Bool.false_eq_true] at supported
      all_goals rfl
    rw [evaluated]
    refine ⟨?_, native_readable i supported t⟩
    intro p n
    have perm := Crypto.ARM64.SHA.instruction_preserves_permissions i supported t
    unfold Arm64.Memory.canWrite
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm, show ∀ q,
          (Arm64.execInstWithSvc Arm64.noSyscalls i t).mem.perm q = t.mem.perm q from perm, ih]
  induction run with
  | done => exact .refl _
  | step _ _ known _ _ ih => exact (grants _ _ known).trans ih
  | ret _ _ known _ => exact grants _ _ known

theorem finish_sha_run (fast : Bool) {base : Addr} {s : State} {message : ByteList}
    {extent : Nat} {authority : Authority} (entry : FinishSHAEntry fast base s.cpu message extent authority) :
    ∃ out trace, FinishSHAExecution fast base s out message trace ∧ FinishSHAResult fast s out message := by
  cases fast
  · have caller : CallerEntry base s.cpu message extent := entry
    obtain ⟨out, trace, result⟩ := sha_actual_call caller
    refine ⟨⟨out, s.fpcr⟩, trace, ⟨result, rfl⟩, result.returnAddress, result.running, result.abi.stack,
      result.status, rfl, result.abi.nonvolatile, ?_, result.abi.fpsr, result.abi.threadPointer,
      result.digest, result.frame, result.grants⟩
    intro r _ _
    exact congrArg (fun regs => regs.read r) result.abi.vectors
  · have caller : Crypto.ARM64.SHA.CallerEntry base s.cpu message extent authority := entry
    obtain ⟨out, events, run, observed, result, fpcr, _, _⟩ :=
      Crypto.ARM64.SHA.native_typed_first_return (s := s) caller
    refine ⟨out, events.map Crypto.ARM64.SHA.Event.observation, ⟨events, run, observed, rfl⟩,
      result.pc, result.live, result.stack, result.status, fpcr, result.saved, result.vectors,
      result.fpStatus, result.threadPointer, ?_, result.frame, native_grants observed⟩
    unfold sha256 digest
    rw [if_neg (Nat.not_le.mpr caller.length)]
    exact result.digest

end Crypto.HMACSHA256.ARM64
