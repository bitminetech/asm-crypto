import Proofs.KzgComputeChallenge.ARMEncodeArgs
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.Baseline (CallAccess)
variable {base : Word} {s u : State} {size : Nat} {c : Invocation rom base s size}

def encodeTrace (base sp : Word) : Trace :=
  [straightObs (base + 140#64) sp,straightObs (base + 144#64) sp,
   ⟨base + 148#64,encodeBase base,sp,sp,[]⟩]

theorem encode_path (h : Intact c u) (pc : u.pc = base + 140#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (encodeTrace base u.sp) (runDecoded (prepareEncode ++ [encodeCall]) u) ∧
    Allowed rom base s size (encodeTrace base u.sp) := by
  constructor
  · have effect := prepare_encode_effect u
    have head := straight encode_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (encodeReady u).pc = base + BitVec.ofNat 64 148 := by
      change u.pc + 8#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute encodeCall (encodeReady u) =
        ((encodeReady u).writeReg64 .lr (base + 152#64)).setPC (encodeBase base) := by
      rw [encodeCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump encode_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareEncode u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp] := rfl
    have final : instructionObservation encodeCall (encodeReady u) =
        ⟨base + 148#64,encodeBase base,u.sp,u.sp,[]⟩ := by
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
    · exact c.fetch 140 (by decide) (base + 140#64 + 4#64) u.sp
    · exact c.fetch 144 (by decide) (base + 144#64 + 4#64) u.sp
    · exact c.fetch 148 (by decide) (encodeBase base) u.sp

end Crypto.Kzg.ComputeChallenge.ARM64
