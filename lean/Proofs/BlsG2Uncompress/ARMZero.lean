import Proofs.BlsG2Uncompress.ARMEntry
import Proofs.BlsG2Uncompress.Zero
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.HMACSHA256.ARM64 (writeWords decodedEvents decodedEvents_append)

private def pair := Arm64.Instr.stp .W64 .xzr .xzr (.PostIndex .x12 16)

private theorem zero_pair (s : State)
    (low : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (high : s.mem.canWrite (s.readReg64 .x12+8) 8 = true) :
    let out := runDecoded [pair] s
    out.mem = (s.mem.write64 (s.readReg64 .x12) 0).write64 (s.readReg64 .x12+8) 0 ∧
    out.readReg64 .x12 = s.readReg64 .x12+16 ∧ out.pc = s.pc+4 ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at low high
  simp (config := {decide := true}) [pair, runDecoded, Arm64.execInstWithSvc, Arm64.execStp,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized, low, high]

def zeroPairEvent (pc sp dest : BitVec 64) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, [⟨true, dest, 8⟩, ⟨true, dest + 8#64, 8⟩]⟩

def zeroPairEvents (pc sp dest : BitVec 64) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => zeroPairEvents pc sp dest n ++
      [zeroPairEvent (pc + BitVec.ofNat 64 (4*n)) sp (dest + BitVec.ofNat 64 (16*n))]

def zeroEvents (pc sp dest : BitVec 64) (pairs : Nat) : List InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, []⟩ :: zeroPairEvents (pc + 4#64) sp dest pairs

theorem zero_events_length (pc sp dest : BitVec 64) (pairs : Nat) :
    (zeroEvents pc sp dest pairs).length = pairs + 1 := by
  have len (n : Nat) : (zeroPairEvents (pc + 4#64) sp dest n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [zeroPairEvents, List.length_append, ih]; rfl
  rw [zeroEvents, List.length_cons, len]

private theorem zero_prefix (s : State) (bound n : Nat) (fits : n ≤ bound)
    (writes : ∀ i : Fin (2*bound), s.mem.canWrite (s.readReg64 .x12 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded (List.replicate n pair) s
    out.mem = writeWords s.mem (s.readReg64 .x12) (fun _ => 0) (2*n) ∧
    out.readReg64 .x12 = s.readReg64 .x12+BitVec.ofNat 64 (16*n) ∧
    out.pc = s.pc+BitVec.ofNat 64 (4*n) ∧ out.sp = s.sp ∧ out.status = s.status ∧
    decodedEvents (List.replicate n pair) s = zeroPairEvents s.pc s.sp (s.readReg64 .x12) n := by
  induction n with
  | zero => simp [runDecoded,writeWords,decodedEvents,zeroPairEvents]
  | succ n ih =>
    let mid := runDecoded (List.replicate n pair) s
    obtain ⟨mem,ptr,pc,sp,live,events⟩ := ih (by omega)
    have next := zero_pair mid
      (by
        rw [mem,ptr,Crypto.HMACSHA256.ARM64.writeWords_canWrite]
        rw [show BitVec.ofNat 64 (16*n) = BitVec.ofNat 64 (8*(2*n)) by congr 1; omega]
        exact writes ⟨2*n,by omega⟩)
      (by
        rw [mem,ptr,Crypto.HMACSHA256.ARM64.writeWords_canWrite,BitVec.add_assoc]
        change s.mem.canWrite (s.readReg64 .x12 + (BitVec.ofNat 64 (16*n) + BitVec.ofNat 64 8)) 8 = true
        rw [← BitVec.ofNat_add]
        rw [show BitVec.ofNat 64 (16*n+8) = BitVec.ofNat 64 (8*(2*n+1)) by congr 1; omega]
        exact writes ⟨2*n+1,by omega⟩)
    rw [List.replicate_succ',run_append]
    obtain ⟨mem', ptr', pc', sp', live'⟩ := next
    refine ⟨?_, ?_, ?_, sp'.trans sp, live'.trans live, ?_⟩
    · rw [mem',mem,ptr,show 2*(n+1) = (2*n+1)+1 by omega]
      simp only [writeWords]
      rw [show BitVec.ofNat 64 (16*n) = BitVec.ofNat 64 (8*(2*n)) by congr 1; omega]
      rw [BitVec.add_assoc]
      have address : BitVec.ofNat 64 (8*(2*n)) + BitVec.ofNat 64 8 = BitVec.ofNat 64 (8*(2*n+1)) := by
        rw [← BitVec.ofNat_add]
        congr 1
      exact congrArg (fun p => ((writeWords s.mem (s.readReg64 .x12) (fun _ => 0) (2*n)).write64
        (s.readReg64 .x12+BitVec.ofNat 64 (8*(2*n))) 0).write64 (s.readReg64 .x12+p) 0) address
    · rw [ptr',ptr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    · rw [pc',pc,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
      rfl

    · rw [decodedEvents_append, events, zeroPairEvents]
      congr 1
      change [instructionObservation pair mid] = _
      have observe : instructionObservation pair mid =
          zeroPairEvent mid.pc mid.sp (mid.readReg64 .x12) := by
        unfold instructionObservation
        change (⟨mid.pc, (runDecoded [pair] mid).pc, mid.sp, (runDecoded [pair] mid).sp,
          dataAccesses pair mid⟩ : InstructionObservation) = _
        rw [pc', sp']
        rfl
      rw [observe, pc, sp, ptr]

def zeroStart : ZeroSite → Nat
  | .infinityX => 0xd4
  | .infinityYZ => 0x108
  | .finiteZ => 0x208

def zeroBase : ZeroSite → Arm64.Reg
  | .infinityX | .infinityYZ => .x20
  | .finiteZ => .sp

def zeroCode (site : ZeroSite) :=
  addImm .x12 (zeroBase site) (BitVec.ofNat 12 site.offset) :: List.replicate site.pairs pair

theorem zero_shape (site : ZeroSite) :
    slice (zeroStart site) (zeroStart site + 4 + 4 * site.pairs) = zeroCode site := by
  cases site <;> decide +kernel

theorem zero_output (site : ZeroSite) (s : State)
    (writes : ∀ i : Fin site.words, s.mem.canWrite
      (site.dest (s.readReg64 .x20) s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded (zeroCode site) s
    out.mem = writeWords s.mem (site.dest (s.readReg64 .x20) s.sp) (fun _ => 0) site.words ∧
      out.pc = s.pc + 4#64 + BitVec.ofNat 64 (4 * site.pairs) ∧ out.sp = s.sp ∧ out.status = s.status ∧
      decodedEvents (zeroCode site) s =
        zeroEvents s.pc s.sp (site.dest (s.readReg64 .x20) s.sp) site.pairs := by
  let head := addImm .x12 (zeroBase site) (BitVec.ofNat 12 site.offset)
  let mid := runDecoded [head] s
  have ptr : mid.readReg64 .x12 = site.dest (s.readReg64 .x20) s.sp := by
    cases site <;> simp (config := {decide := true}) [mid, head, zeroBase, ZeroSite.dest, ZeroSite.offset,
      addImm, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      State.writeReg, State.writeReg64, State.readReg, State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, State.advancePC, addWithCarry64_add]
  have writable : ∀ i : Fin site.words, mid.mem.canWrite
      (mid.readReg64 .x12 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [ptr]
    exact writes i
  obtain ⟨mem, _, pc, sp, live, trace⟩ := zero_prefix mid site.pairs site.pairs (Nat.le_refl _) writable
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨by rw [← show mid.mem = s.mem from rfl, ← ptr]; exact mem, pc, sp, live, ?_⟩
  rw [ptr] at trace
  change instructionObservation head s :: decodedEvents (List.replicate site.pairs pair) mid = _
  rw [trace]
  rfl

#print axioms zero_events_length
#print axioms zero_shape
#print axioms zero_output

end Crypto.BlsG2Uncompress.ARM64
