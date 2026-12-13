import Proofs.HMACSHA256.ARM64ScalarKeyLong
import Proofs.HMACSHA256.ARM64AcceleratedKeyLong

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

def ProfileSerialSteps (fast : Bool) (os : System) (base : Addr) (s out : Crypto.ARM64.CallFrame.State)
    (input : ByteList) : Prop :=
  let routine := programAt (armKey os fast) base
  let target := relocatedKeyTarget os fast base
  (input.bytes.size ≤ 64 ∧ RoutineLocalSteps routine s.cpu (acceleratedKeyShortTrace base s.cpu input) out.cpu) ∨
    (64 < input.bytes.size ∧ ∃ tested entered after,
      RoutineLocalSteps routine s.cpu (acceleratedKeyLongPrefix base s.cpu) tested ∧
      Arm64.Step routine tested entered ∧
      (if fast then ∃ events, Crypto.ARM64.SHA.runFramed target events.length ⟨entered, s.fpcr⟩ = some (after, events)
       else Crypto.ARM64.CallFrame.FramedReturn target (512 + 4000 * ((input.bytes.size + 8) / 64 + 1))
          ⟨entered, s.fpcr⟩ after) ∧
      RoutineLocalSteps routine after.cpu (acceleratedKeyReturnTrace base s.cpu) out.cpu)

def ProfileSerialResult (fast : Bool) (s out : Crypto.ARM64.CallFrame.State) (input : ByteList) : Prop :=
  out.cpu.sp = s.cpu.sp ∧ out.cpu.pc = s.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
  out.cpu.readReg64 .x0 = 0 ∧ out.fpcr = s.fpcr ∧
  (∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = s.cpu.readReg64 (savedRegister i.val)) ∧
  out.cpu.readReg64 (.gpr 18#5) = s.cpu.readReg64 (.gpr 18#5) ∧
  Crypto.ARM64.SHA.PreservedVectors s.cpu out.cpu ∧ out.cpu.fpsr = s.cpu.fpsr ∧ out.cpu.tpidrEl0 = s.cpu.tpidrEl0 ∧
  (∀ i : Fin 64, out.cpu.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec) ∧
  (∀ p, ¬ (profileKeyFrame fast s.cpu).Contains p → ¬ (keyOutput s.cpu).Contains p → out.cpu.mem.cells p = s.cpu.mem.cells p)

theorem profile_key_full_serial (fast : Bool) (os : System) (base : Addr) (s : Crypto.ARM64.CallFrame.State)
    (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller fast os base s.cpu input extent authority) :
    ∃ out, ProfileSerialSteps fast os base s out input ∧ ProfileSerialResult fast s out input := by
  by_cases short : input.bytes.size ≤ 64
  · obtain ⟨out, _, run, _, rfl, stack, pc, live, status, fpcr, platform, saved, bytes, frame⟩ :=
      profile_key_short_first_return fast os base s input extent authority caller short
    exact ⟨out, .inl ⟨short, run⟩, stack, pc, live, status, fpcr, saved, congrArg Prod.fst platform,
      (fun r _ _ => congrArg (fun p => p.2.1.read r) platform),
      congrArg (fun p => p.2.2.1) platform, congrArg (fun p => p.2.2.2) platform, bytes, frame⟩
  · have long := Nat.lt_of_not_ge short
    cases fast with
    | false =>
      obtain ⟨tested, _, after, out, _, _, hash, pre, _, rfl, branch, _, _, _, loaded, rfl, entry, _, _, framed,
        post, _, rfl, stack, pc, live, status, fpcr, saved, x18, vectors, fpsr, tls, bytes, frame⟩ :=
        scalar_key_long_first_return os base s input extent authority caller long
      exact ⟨out, .inr ⟨long, tested, _, after, pre, fetched_relocated_key_call os false base tested branch entry.running loaded, framed, post⟩,
        stack, pc, live, status, fpcr, saved, x18, (fun r _ _ => congrArg (fun vf => vf.read r) vectors), fpsr, tls, bytes, frame⟩
    | true =>
      obtain ⟨tested, entered, after, out, _, _, hash, pre, _, rfl, _, _, _, _, _, _, _, transfer, _, _, framed,
        post, _, rfl, result⟩ :=
        accelerated_key_long_first_return os base s input extent authority caller long
      exact ⟨out, .inr ⟨long, tested, entered, after, pre, transfer, ⟨hash, framed⟩, post⟩, result⟩

end Crypto.HMACSHA256.ARM64
