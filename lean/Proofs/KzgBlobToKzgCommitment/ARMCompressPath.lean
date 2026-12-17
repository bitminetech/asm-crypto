import Proofs.KzgBlobToKzgCommitment.ARMEdges
import Proofs.KzgBlobToKzgCommitment.ARMArguments
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.Baseline (CallAccess)
variable {base : Word} {s u : State} {size : Nat} {c : Invocation rom base s size}

def compressTrace (base sp : Word) : Trace :=
  [straightObs (base + 156#64) sp, straightObs (base + 160#64) sp, ⟨base + 164#64,compressBase base,sp,sp,[]⟩]

theorem compress_path (h : Intact c u) (pc : u.pc = base + 156#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (compressTrace base u.sp) (runDecoded (prepareCompress ++ [compressCall]) u) ∧
    Allowed rom base s size (compressTrace base u.sp) := by
  constructor
  · have effect := prepare_compress_effect u
    have head := straight compress_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (compressReady u).pc = base + BitVec.ofNat 64 164 := by
      change u.pc + 8#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute compressCall (compressReady u) =
        ((compressReady u).writeReg64 .lr (base + 168#64)).setPC (compressBase base) := by
      rw [compressCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump compress_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareCompress u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp] := rfl
    have final : instructionObservation compressCall (compressReady u) =
        ⟨base + 164#64,compressBase base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute compressCall (compressReady u)).pc _ (execute compressCall (compressReady u)).sp _ = _
      rw [edge]
      rfl
    rw [trace,final,pc] at path
    simp only [BitVec.add_assoc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [compressTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact c.fetch 156 (by decide) (base + 156#64 + 4#64) u.sp
    · exact c.fetch 160 (by decide) (base + 160#64 + 4#64) u.sp
    · exact c.fetch 164 (by decide) (compressBase base) u.sp

#print axioms compress_path
end Crypto.Kzg.BlobToKzgCommitment.ARM64
