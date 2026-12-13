import Proofs.HMACSHA256.FinishProfileCalls
import Proofs.HMACSHA256.X86FinishResources
import Proofs.X86_64.SHAPlatform

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.Baseline (Authority Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev FinishSHAPlatform := Crypto.X86_64.SHA.stablePlatform

def finishSHAFrameBytes (fast : Bool) : Nat := if fast then 136 else 504

def finishSHAFrame (fast : Bool) (s : Cpu) : Region :=
  if fast then ⟨Crypto.X86_64.SHA.stackBuffer s, 136⟩ else Crypto.X86_64.stackRegion s

def FinishSHAEntry (fast : Bool) (base : Val) (s : Cpu) (message : ByteList)
    (extent : Nat) (authority : Authority) : Prop :=
  if fast then Crypto.X86_64.SHA.CallerEntry base s message extent authority
  else PermissionEntry base s message extent authority

def finishSHAEvent (e : Crypto.X86_64.SHA.Event) : Event :=
  (e.observation.pc, e.instruction, e.observation.accesses.map fun a => ⟨a.write, a.address, a.bytes⟩)

def FinishSHAExecution (fast : Bool) (base : Val) (s out : Cpu) (message : ByteList)
    (extent : Nat) (authority : Authority) (trace : List Event) : Prop :=
  if fast then ∃ events,
    Crypto.X86_64.SHA.runObserved base (Crypto.X86_64.SHA.nativeCallCode message.bytes).length s = some (out, events) ∧
    events.map Crypto.X86_64.SHA.Event.instruction = Crypto.X86_64.SHA.nativeCallCode message.bytes ∧
    trace = events.map finishSHAEvent
  else NativeSerial base s out message extent authority trace

structure FinishSHAResult (fast : Bool) (s out : Cpu) (message : ByteList) : Prop where
  live : out.ms = none
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  digest : memoryBytes32 (byteView out.mem) (s.regs.get .rsi) = (sha256 message).2.map UInt8.toBitVec
  frame : ∀ p, ¬ (outputRegion s).Contains p → ¬ (finishSHAFrame fast s).Contains p → out.mem.read p = s.mem.read p
  platform : FinishSHAPlatform out = FinishSHAPlatform s

private theorem ofFn_byte_bits {n : Nat} (f : Fin n → BitVec 8) (j : Fin n) :
    f j = (ByteArray.mk (Array.ofFn (fun k => UInt8.ofNat (f k).toNat)))[j.val]!.toBitVec := by
  let block : ByteArray := ⟨Array.ofFn (fun k => UInt8.ofNat (f k).toNat)⟩
  have bound : j.val < block.size := by
    simpa only [block, ByteArray.size, Array.size_ofFn] using j.isLt
  rw [getElem!_pos block j.val bound]
  change f j = ((Array.ofFn (fun k => UInt8.ofNat (f k).toNat))[j.val]).toBitVec
  rw [Array.getElem_ofFn, UInt8.toBitVec_ofNat', BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem finish_sha_run (fast : Bool) {base : Val} {s : Cpu} {message : ByteList} {extent : Nat}
    {authority : Authority} (entry : FinishSHAEntry fast base s message extent authority) :
    ∃ out trace, FinishSHAExecution fast base s out message extent authority trace ∧
      FinishSHAResult fast s out message := by
  cases fast
  · have caller : PermissionEntry base s message extent authority := entry
    obtain ⟨out, trace, run, _⟩ := sha256_callee caller
    refine ⟨out, trace, run, ⟨run.result.live, run.result.pc, run.result.stack, run.result.status,
      run.result.saved, run.result.digest, run.result.frame, ?_⟩⟩
    exact congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2)) run.platform
  · have caller : Crypto.X86_64.SHA.CallerEntry base s message extent authority := entry
    obtain ⟨out, events, run, tape, result, frame, _⟩ := Crypto.X86_64.SHA.native_typed_first_return caller
    have live : out.ms = none := by
      have okay := result.live
      cases h : out.ms with
      | none => rfl
      | some => simp [Cpu.stopped, h] at okay
    have projected := Crypto.X86_64.SHA.runObserved.toSteps run
    rw [tape] at projected
    have platform := projected.toLoaded.platform (Crypto.X86_64.SHA.native_tape_platform message.bytes)
    refine ⟨out, events.map finishSHAEvent, ⟨events, run, tape, rfl⟩, ⟨live, result.pc, result.stack,
      result.status, ?_, ?_, fun p offOutput offStack => frame p offStack offOutput, platform⟩⟩
    · intro i
      apply result.saved
      fin_cases i <;> simp [savedReg, Crypto.X86_64.SHA.ShouldPreserve]
    · apply Vector.ext
      intro i hi
      simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map, byteView_read]
      let j : Fin 32 := ⟨i, hi⟩
      let f := fun k : Fin 32 => out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 k.val)
      let block : ByteArray := ⟨Array.ofFn (fun k => UInt8.ofNat (f k).toNat)⟩
      have blockEq : block = EthLib.Base.packBytes (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes) := result.digest
      have byte := (ofFn_byte_bits f j).trans (congrArg (fun bytes : ByteArray => bytes[j.val]!.toBitVec) blockEq)
      unfold sha256 digest
      rw [if_neg (Nat.not_le.mpr caller.limit)]
      have bound : i < (EthLib.Base.packBytes (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes)).size := by
        change i < (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes).toArray.size
        rw [Vector.size_toArray]
        exact hi
      exact byte.trans (congrArg UInt8.toBitVec
        (getElem!_pos (EthLib.Base.packBytes (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes)) i bound))

end Crypto.HMACSHA256.X86_64
