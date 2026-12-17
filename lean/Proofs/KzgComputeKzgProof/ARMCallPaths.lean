import Proofs.KzgComputeKzgProof.ARMEdges
import Proofs.KzgComputeKzgProof.ARMArguments
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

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

def decodeTrace (base sp : Word) : Trace :=
  [straightObs (base + 96#64) sp,
   straightObs (base + 100#64) sp,
   straightObs (base + 104#64) sp, ⟨base + 108#64,decodeBase base,sp,sp,[]⟩]

theorem decode_path (h : Intact c u) (pc : u.pc = base + 96#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (decodeTrace base u.sp) (runDecoded (prepareDecode ++ [decodeCall]) u) ∧
    Allowed rom base s size (decodeTrace base u.sp) := by
  constructor
  · have effect := prepare_decode_effect u
    have head := straight decode_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (decodeReady u).pc = base + BitVec.ofNat 64 108 := by
      change u.pc + 12#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute decodeCall (decodeReady u) =
        ((decodeReady u).writeReg64 .lr (base + 112#64)).setPC (decodeBase base) := by
      rw [decodeCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump decode_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareDecode u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64) u.sp] := rfl
    have final : instructionObservation decodeCall (decodeReady u) =
        ⟨base + 108#64,decodeBase base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute decodeCall (decodeReady u)).pc _ (execute decodeCall (decodeReady u)).sp _ = _
      rw [edge]
      rfl
    rw [trace,final,pc] at path
    simp only [BitVec.add_assoc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [decodeTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact c.fetch 96 (by decide) (base + 96#64 + 4#64) u.sp
    · exact c.fetch 100 (by decide) (base + 100#64 + 4#64) u.sp
    · exact c.fetch 104 (by decide) (base + 104#64 + 4#64) u.sp
    · exact c.fetch 108 (by decide) (decodeBase base) u.sp

#print axioms decode_path

def openingTrace (base sp : Word) : Trace :=
  [straightObs (base + 116#64) sp,
   straightObs (base + 120#64) sp,
   straightObs (base + 124#64) sp,
   straightObs (base + 128#64) sp,
   straightObs (base + 132#64) sp,
   straightObs (base + 136#64) sp, ⟨base + 140#64,openingBase base,sp,sp,[]⟩]

theorem opening_path (h : Intact c u) (pc : u.pc = base + 116#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (openingTrace base u.sp) (runDecoded (prepareOpening ++ [openingCall]) u) ∧
    Allowed rom base s size (openingTrace base u.sp) := by
  constructor
  · have effect := prepare_opening_effect u
    have head := straight opening_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (openingReady u).pc = base + BitVec.ofNat 64 140 := by
      change u.pc + 24#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute openingCall (openingReady u) =
        ((openingReady u).writeReg64 .lr (base + 144#64)).setPC (openingBase base) := by
      rw [openingCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump opening_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareOpening u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64 + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64 + 4#64 + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) u.sp] := rfl
    have final : instructionObservation openingCall (openingReady u) =
        ⟨base + 140#64,openingBase base,u.sp,u.sp,[]⟩ := by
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
    · exact c.fetch 116 (by decide) (base + 116#64 + 4#64) u.sp
    · exact c.fetch 120 (by decide) (base + 120#64 + 4#64) u.sp
    · exact c.fetch 124 (by decide) (base + 124#64 + 4#64) u.sp
    · exact c.fetch 128 (by decide) (base + 128#64 + 4#64) u.sp
    · exact c.fetch 132 (by decide) (base + 132#64 + 4#64) u.sp
    · exact c.fetch 136 (by decide) (base + 136#64 + 4#64) u.sp
    · exact c.fetch 140 (by decide) (openingBase base) u.sp

#print axioms opening_path

def compressTrace (base sp : Word) : Trace :=
  [straightObs (base + 144#64) sp,
   straightObs (base + 148#64) sp, ⟨base + 152#64,compressBase base,sp,sp,[]⟩]

theorem compress_path (h : Intact c u) (pc : u.pc = base + 144#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (compressTrace base u.sp) (runDecoded (prepareCompress ++ [compressCall]) u) ∧
    Allowed rom base s size (compressTrace base u.sp) := by
  constructor
  · have effect := prepare_compress_effect u
    have head := straight compress_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (compressReady u).pc = base + BitVec.ofNat 64 152 := by
      change u.pc + 8#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute compressCall (compressReady u) =
        ((compressReady u).writeReg64 .lr (base + 156#64)).setPC (compressBase base) := by
      rw [compressCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump compress_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareCompress u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp] := rfl
    have final : instructionObservation compressCall (compressReady u) =
        ⟨base + 152#64,compressBase base,u.sp,u.sp,[]⟩ := by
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
    · exact c.fetch 144 (by decide) (base + 144#64 + 4#64) u.sp
    · exact c.fetch 148 (by decide) (base + 148#64 + 4#64) u.sp
    · exact c.fetch 152 (by decide) (compressBase base) u.sp

#print axioms compress_path

def encodeTrace (base sp : Word) : Trace :=
  [straightObs (base + 156#64) sp,
   straightObs (base + 160#64) sp, ⟨base + 164#64,encodeBase base,sp,sp,[]⟩]

theorem encode_path (h : Intact c u) (pc : u.pc = base + 156#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (encodeTrace base u.sp) (runDecoded (prepareEncode ++ [encodeCall]) u) ∧
    Allowed rom base s size (encodeTrace base u.sp) := by
  constructor
  · have effect := prepare_encode_effect u
    have head := straight encode_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (encodeReady u).pc = base + BitVec.ofNat 64 164 := by
      change u.pc + 8#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute encodeCall (encodeReady u) =
        ((encodeReady u).writeReg64 .lr (base + 168#64)).setPC (encodeBase base) := by
      rw [encodeCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump encode_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareEncode u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp] := rfl
    have final : instructionObservation encodeCall (encodeReady u) =
        ⟨base + 164#64,encodeBase base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute encodeCall (encodeReady u)).pc _ (execute encodeCall (encodeReady u)).sp _ = _
      rw [edge]
      rfl
    rw [trace,final,pc] at path
    simp only [BitVec.add_assoc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [encodeTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact c.fetch 156 (by decide) (base + 156#64 + 4#64) u.sp
    · exact c.fetch 160 (by decide) (base + 160#64 + 4#64) u.sp
    · exact c.fetch 164 (by decide) (encodeBase base) u.sp

#print axioms encode_path


end Crypto.Kzg.ComputeKzgProof.ARM64
