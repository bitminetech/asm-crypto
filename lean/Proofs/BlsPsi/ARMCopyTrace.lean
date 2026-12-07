import Proofs.BlsPsi.ARMCoordinateSetup
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget Copied)

def copyPairEvents (pc sp src dst : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[⟨false,src,8⟩,⟨false,src+8#64,8⟩]⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,[⟨true,dst,8⟩,⟨true,dst+8#64,8⟩]⟩]

set_option maxRecDepth 15000 in
theorem copy_pair_events (s : State)
    (r0 : s.mem.canRead (pairSource s) 8 = true) (r1 : s.mem.canRead (pairSource s+8#64) 8 = true)
    (w0 : s.mem.canWrite (pairTarget s) 8 = true) (w1 : s.mem.canWrite (pairTarget s+8#64) 8 = true) :
    decodedEvents copyPair s = copyPairEvents s.pc s.sp (pairSource s) (pairTarget s) := by
  simp (config := {decide := true}) [pairSource,pairTarget,State.readReg64,RegFile.read,Reg.x11,Reg.x12] at r0 r1 w0 w1
  simp (config := {decide := true}) [copyPair,copyPairEvents,pairSource,pairTarget,decodedEvents,instructionObservation,
    dataAccesses,MemWidth.bytes,execute,execInstWithSvc,execLdp,execStp,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,evalAddrMode,State.setMem,Memory.readSized,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,
    r0,r1,w0,w1,BitVec.add_assoc]

def copyEvents (pc sp src dst : Address) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => copyEvents pc sp src dst n ++
      copyPairEvents (pc+BitVec.ofNat 64 (8*n)) sp (src+BitVec.ofNat 64 (16*n)) (dst+BitVec.ofNat 64 (16*n))

theorem copy_prefix_events (s : State)
    (d : (copiedRegion (pairTarget s) 6).Valid) (r : (copiedRegion (pairSource s) 6).Valid)
    (shares : pairTarget s = pairSource s ∨
       (copiedRegion (pairTarget s) 6).Disjoint (copiedRegion (pairSource s) 6))
    (readable : ∀ i : Fin 6, s.mem.canRead (pairSource s+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true)
    (writable : ∀ i : Fin 6, s.mem.canWrite (pairTarget s+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true)
    (n : Nat) (fits : n ≤ 3) :
    decodedEvents (List.replicate n copyPair).flatten s =
      copyEvents s.pc s.sp (pairSource s) (pairTarget s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t := runDecoded (List.replicate n copyPair).flatten s
    have done : Copied s t n := copy_real_prefix s d r shares readable writable n (by omega)
    have lo : 8*(2*n) = 16*n := by omega
    have hi : 8*(2*n+1) = 16*n+8 := by omega
    have r0 : t.mem.canRead (pairSource t) 8 = true := by
      rw [done.memory,done.source,← lo]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2*n,by omega⟩)
    have r1 : t.mem.canRead (pairSource t+8#64) 8 = true := by
      rw [done.memory,done.source,BitVec.add_assoc,← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add,← hi]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2*n+1,by omega⟩)
    have w0 : t.mem.canWrite (pairTarget t) 8 = true := by
      rw [done.memory,done.target,← lo,copyWords,writeWords_canWrite]
      exact writable ⟨2*n,by omega⟩
    have w1 : t.mem.canWrite (pairTarget t+8#64) 8 = true := by
      rw [done.memory,done.target,BitVec.add_assoc,← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add,← hi,copyWords,writeWords_canWrite]
      exact writable ⟨2*n+1,by omega⟩
    simp only [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      decodedEvents_append,ih (by omega),copyEvents]
    change _ ++ decodedEvents copyPair t = _
    rw [copy_pair_events t r0 r1 w0 w1,done.pc,done.stack,done.source,done.target]

end Crypto.BlsPsi.ARM64
