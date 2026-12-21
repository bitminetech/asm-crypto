import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearTrace
import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationFetch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
open Crypto.BlsExpandMessageXmd.ARM64 (load)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (back)

theorem front (k : Linear) (s : State) (g : Read k s) :
    decodedEvents (fetch k) s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[]⟩,
       ⟨s.pc+8#64,s.pc+12#64,s.sp,s.sp,match k with
         | .interpolant => [] | .commitments => load (s.sp+16#64) | _ => load (s.sp+24#64)⟩,
       ⟨s.pc+12#64,s.pc+16#64,s.sp,s.sp,match k with
         | .interpolant => [] | .commitments => load (s.sp+48#64)
         | .proofs => load (s.sp+40#64) | .scaled => load (s.sp+64#64)⟩,
       ⟨s.pc+16#64,s.pc+20#64,s.sp,s.sp,match k with
         | .commitments => load (s.sp+88#64) | _ => []⟩,
       ⟨s.pc+20#64,s.pc+24#64,s.sp,s.sp,load (s.sp+80#64)⟩] := by
  obtain ⟨align,buf,parts⟩ := g
  simp [State.spAligned] at align
  cases k
  all_goals dsimp only at parts
  all_goals try obtain ⟨pa,rest⟩ := parts
  all_goals try obtain ⟨pb,pp⟩ := rest
  all_goals
    simp (config := {decide := true}) [*,fetch,load,move,decodedEvents,instructionObservation,
      dataAccesses,execInstWithSvc,execMoveWide,execLogicalShift,evalLogical,shiftVal,shift64,
      execAddSubImm,evalAddSub,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg,State.readReg64,
      State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,BitVec.add_assoc]

theorem same_trace (k : Linear) (s t : State)
    (read : Read k s) (write : Store (runDecoded (fetch k) s))
    (read' : Read k t) (write' : Store (runDecoded (fetch k) t))
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (ptr : word s 80 = word t 80) :
    decodedEvents (code k) s = decodedEvents (code k) t := by
  obtain ⟨keep,a,_,_,_,_,b,_⟩ := fetched k s read
  obtain ⟨keep',d,_,_,_,_,e,_⟩ := fetched k t read'
  rw [code,List.append_assoc,decodedEvents_append (fetch k),decodedEvents_append (fetch k),
    front k s read,front k t read',back _ write,back _ write',a,b,keep.1,d,e,keep'.1,pc,sp,ptr]
  cases k <;> rfl

#print axioms front
#print axioms same_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
