import Proofs.KzgComputeBlobKzgProof.ARMEdges
import Proofs.KzgComputeBlobKzgProof.ARMArguments
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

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

def openingTrace (base sp : Word) : Trace :=
  [straightObs (base + 140#64) sp,
   straightObs (base + 144#64) sp,
   straightObs (base + 148#64) sp,
   straightObs (base + 152#64) sp,
   straightObs (base + 156#64) sp,
   straightObs (base + 160#64) sp, ⟨base + 164#64,openingBase base,sp,sp,[]⟩]

theorem opening_path (h : Intact c u) (pc : u.pc = base + 140#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (openingTrace base u.sp) (runDecoded (prepareOpening ++ [openingCall]) u) ∧
    Allowed rom base s size (openingTrace base u.sp) := by
  constructor
  · have effect := prepare_opening_effect u
    have head := straight opening_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (openingReady u).pc = base + BitVec.ofNat 64 164 := by
      change u.pc + 24#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute openingCall (openingReady u) =
        ((openingReady u).writeReg64 .lr (base + 168#64)).setPC (openingBase base) := by
      rw [openingCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump opening_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareOpening u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64 + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64 + 4#64 + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) u.sp] := rfl
    have final : instructionObservation openingCall (openingReady u) =
        ⟨base + 164#64,openingBase base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute openingCall (openingReady u)).pc _ (execute openingCall (openingReady u)).sp _ = _
      rw [edge]
      rfl
    rw [trace,final,pc] at path
    simp only [BitVec.add_assoc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [openingTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c.fetch 140 (by decide) (base + 140#64 + 4#64) u.sp
    · exact c.fetch 144 (by decide) (base + 144#64 + 4#64) u.sp
    · exact c.fetch 148 (by decide) (base + 148#64 + 4#64) u.sp
    · exact c.fetch 152 (by decide) (base + 152#64 + 4#64) u.sp
    · exact c.fetch 156 (by decide) (base + 156#64 + 4#64) u.sp
    · exact c.fetch 160 (by decide) (base + 160#64 + 4#64) u.sp
    · exact c.fetch 164 (by decide) (openingBase base) u.sp

#print axioms opening_path

def compressTrace (base sp : Word) : Trace :=
  [straightObs (base + 168#64) sp,
   straightObs (base + 172#64) sp, ⟨base + 176#64,compressBase base,sp,sp,[]⟩]

theorem compress_path (h : Intact c u) (pc : u.pc = base + 168#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (compressTrace base u.sp) (runDecoded (prepareCompress ++ [compressCall]) u) ∧
    Allowed rom base s size (compressTrace base u.sp) := by
  constructor
  · have effect := prepare_compress_effect u
    have head := straight compress_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (compressReady u).pc = base + BitVec.ofNat 64 176 := by
      change u.pc + 8#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute compressCall (compressReady u) =
        ((compressReady u).writeReg64 .lr (base + 180#64)).setPC (compressBase base) := by
      rw [compressCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump compress_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareCompress u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp] := rfl
    have final : instructionObservation compressCall (compressReady u) =
        ⟨base + 176#64,compressBase base,u.sp,u.sp,[]⟩ := by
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
    · exact c.fetch 168 (by decide) (base + 168#64 + 4#64) u.sp
    · exact c.fetch 172 (by decide) (base + 172#64 + 4#64) u.sp
    · exact c.fetch 176 (by decide) (compressBase base) u.sp

#print axioms compress_path


end Crypto.Kzg.ComputeBlobKzgProof.ARM64
