import Proofs.BlsG2Decode.X86Checkpoints
import Proofs.BlsG2Decode.Decision
import Proofs.BlsG2Uncompress.ARMInfinityBytes

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.BlsG2Uncompress.X86_64 (outputCopy output_copy_observations)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)

def callerEncoded (s : Cpu) := BlsG2Uncompress.ARM64.readMemoryBytes (byteView s.mem) (s.regs.get .rdi)

theorem kept_link {adx base rights s t} (res : WrapperResources adx base rights s)
    (kept : KeptSlots s t) :
    t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  let link := slice (fullStack s) 3976 8
  let saved := slice (fullStack s) 3928 48
  have savedValid : saved.Valid := slice_valid _ _ _ res.extent (by change _ ≤ 3984; decide) (by decide)
  have valid : link.Valid := slice_valid _ _ _ res.extent (by change _ ≤ 3984; decide) (by decide)
  have inside (p : Val) (h : link.Contains p) : (returnSlots s).Contains p :=
    HMACSHA256.regionSlice_subset _ 3976 8 3928 56 res.extent (by decide) (by decide)
      (by change _ ≤ 3984; decide) p h
  have same (p : Val) (h : link.Contains p) : t.mem.read p = s.mem.read p := by
    have away : ¬ saved.Contains p := fun hit =>
      slices_disjoint _ 3928 48 3976 8 res.extent (by decide) (by change _ ≤ 3984; decide)
        (by decide) (by decide) p ⟨hit,h⟩
    have distance := caller_outside_delta saved savedValid p away
    have before := frame_saved_outside .key s p (by
      rw [← return_slot_base]
      exact distance)
    rw [frame_saved_memory] at before
    exact (kept p (inside p h)).trans before
  have eq := read_word_of_frame (before := s.mem) (after := t.mem) valid
    (fun p h => by simp only [byteView, Arm64.Memory.ofFn, same p h]) 0 (by change 0 + 8 ≤ 8; decide)
  have addr : link.base + 0#64 = s.regs.get .rsp := by
    change s.regs.get .rsp - 3976#64 + 3976#64 + 0#64 = _
    bv_omega
  rw [addr] at eq
  exact eq

structure Result (s t : Cpu) : Prop where
  abi : CallerABI s t
  preservedPlatform : platformState t = platformState s
  status : t.regs.get .rax = status (callerEncoded s)
  success : ∀ point, reference (callerEncoded s) = some point → callerPoint s t = point
  rollback : reference (callerEncoded s) = none →
    ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p

structure Ready (base : Val) (ok : Bool) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (returnOffset ok)
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 360#64
  saved : KeptSlots s t
  output : match reference (callerEncoded s) with
    | none => ok = false ∧ ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p
    | some point => ok = true ∧ callerPoint s t = point

theorem finish_caller {adx base rights s t} (res : WrapperResources adx base rights s)
    (output : OutputStatic rights s) (image : loaded (bytes adx) base t)
    (platform : platformState t = platformState s) (ok : Bool) (ready : Ready base ok s t) :
    let out := execute (ReturnLane ok) t
    LinkedReplay (wrapperFamily adx base) rights t (observations (ReturnLane ok) t) out ∧ Result s out := by
  obtain ⟨suffix, abi, stat, memory⟩ :=
    retire_wrapper res output image ok ready.pc ready.live ready.stack ready.saved (kept_link res ready.saved)
  refine ⟨suffix, ⟨abi, suffix.keeps_platform.trans platform, ?_, ?_, ?_⟩⟩
  · rw [stat]
    unfold status
    have computed := ready.output
    cases h : reference (callerEncoded s) <;> rw [h] at computed <;> simp [computed.1]
  · intro point h
    have computed := ready.output
    rw [h] at computed
    unfold callerPoint at computed ⊢
    rw [memory]
    exact computed.2
  · intro h p hit
    have computed := ready.output
    rw [h] at computed
    rw [memory]
    exact computed.2 p hit

theorem copy_ready {adx base rights s t} (res : WrapperResources adx base rights s)
    (output : OutputStatic rights s) (image : loaded (bytes adx) base t) {point : BlsG2Neg.Point}
    (ref : reference (callerEncoded s) = some point)
    (pc : t.rip = base + 73#64) (live : t.ms = none) (stack : t.regs.get .rsp = s.regs.get .rsp - 360#64)
    (dst : t.regs.get .rbp = s.regs.get .rsi) (slots : KeptSlots s t)
    (pointValue : readPoint (byteView t.mem) (pointSlot s).base = point) :
    LinkedReplay (wrapperFamily adx base) rights t (observations outputCopy t) (execute outputCopy t) ∧
      Ready base true s (execute outputCopy t) := by
  obtain ⟨copy, nextPC, nextLive, nextSP, result, unchanged⟩ :=
    copy_output_point res output image pc live stack dst
  refine ⟨copy, ⟨nextPC, nextLive, nextSP, slots.relay ?_, ?_⟩⟩
  · intro p held
    exact unchanged p (fun out => output.apart p
      ⟨slice_inside _ 3928 56 res.extent (by change _ ≤ 3984; decide) (by decide) p held, out⟩)
  · rw [ref]
    exact ⟨rfl, result.trans pointValue⟩

theorem finish_public {s t : Cpu} (ok : Bool)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations (ReturnLane ok) s = observations (ReturnLane ok) t := by
  rw [return_events ok s ls, return_events ok t lt, pc, stack]

theorem copy_public {s t : Cpu}
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (dst : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    observations outputCopy s = observations outputCopy t := by
  rw [output_copy_observations s ls, output_copy_observations t lt, pc, stack, dst]

#print axioms kept_link
#print axioms finish_caller
#print axioms copy_ready
#print axioms finish_public
#print axioms copy_public

end Crypto.BlsG2Decode.X86_64
