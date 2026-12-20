import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptCopy

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State Reg)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open private pairCode copyPair pair_effect pair_other from Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptCopy

def off (proof : Bool) : Nat := if proof then 524 else 460
def skip (proof : Bool) : BitVec 64 := if proof then 112 else 0

theorem linked (proof : Bool) {p : Placement} (placed : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) (off proof) (copyFixed48 (skip proof)) = true := by
  have all : arm64ShaCalls.all (fun q =>
      checkStraightLine (Calls.program q) (off proof) (copyFixed48 (skip proof))) = true := by
    cases proof <;> decide +kernel
  exact List.all_eq_true.mp all p placed

structure Start (r : PointRow) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  profile : p ∈ arm64ShaCalls
  code : (Calls.program p base).CodeLoaded s.mem
  pc : s.pc = base + BitVec.ofNat 64 (off r.proof)
  live : s.status = .Running
  src : s.readReg64 .x9 = r.source.base
  dst : s.readReg64 .x28 = (Transcript.record r.scratch r.count r.index).base
  rights : FixedCopyGrants (skip r.proof) s

theorem Start.run {r : PointRow} {p : Placement} {base : BitVec 64} {s : State}
    (h : Start r p base s) (v : r.Valid) :
    let xs := copyFixed48 (skip r.proof)
    let u := runDecoded xs s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (decodedEvents xs s) u ∧
    Transcript.Copied r s.mem u.mem ∧ u.pc = s.pc + 24#64 ∧ u.sp = s.sp ∧ u.status = .Running ∧
    ∀ a : Reg, a ≠ .x10 → a ≠ .x11 → u.readReg64 a = s.readReg64 a := by
  obtain ⟨pc,_,sp,live,regs⟩ := copy48_effect _ _ h.rights
  exact ⟨PointArgs.sequence (linked _ h.profile) h.pc h.code (live.trans h.live),
    copied _ s h.rights v h.src (by rw [h.dst];exact Transcript.dest_base r),
    pc,sp,live.trans h.live,regs⟩

def pairLog (s : State) (g k : BitVec 64) : List InstructionObservation :=
  let r := s.readReg64 .x9 + k
  let w := s.readReg64 .x28 + (g + k)
  [⟨s.pc,s.pc+4#64,s.sp,s.sp,[⟨false,r,8⟩,⟨false,r+8#64,8⟩]⟩,
   ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[⟨true,w,8⟩,⟨true,w+8#64,8⟩]⟩]

theorem pair_log (s : State) (g k : BitVec 64)
    (lo : s.mem.canRead (s.readReg64 .x9 + k) 8 = true)
    (hi : s.mem.canRead (s.readReg64 .x9 + k + 8#64) 8 = true)
    (a : s.mem.canWrite (s.readReg64 .x28 + g + k) 8 = true)
    (b : s.mem.canWrite (s.readReg64 .x28 + g + k + 8#64) 8 = true) :
    decodedEvents (pairCode g k) s = pairLog s g k := by
  simp (config := {decide := true}) [Arm64.State.readReg64,Arm64.RegFile.read,BitVec.add_assoc] at lo hi a b
  simp (config := {decide := true}) [pairLog,pairCode,decodedEvents,instructionObservation,dataAccesses,
    Arm64.execInstWithSvc,Arm64.execLdp,Arm64.execStp,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.MemWidth.bytes,Arm64.Memory.readSized,
    Arm64.Memory.writeSized,Arm64.State.readReg64,Arm64.State.writeReg64,Arm64.State.writeReg,
    Arm64.State.setMem,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.Reg.x28,Arm64.Reg.x10,Arm64.Reg.x11,Arm64.Reg.x9,
    lo,hi,a,b,BitVec.add_assoc]

#print axioms linked
#print axioms Start.run
#print axioms pair_log
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy
