import Proofs.KzgComputeBlobKzgProof.ARMValidateArgs
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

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

def validateTrace (base sp : Word) : Trace :=
  [straightObs (base + 64#64) sp,straightObs (base + 68#64) sp,straightObs (base + 72#64) sp,straightObs (base + 76#64) sp,
   ⟨base + 80#64,validateBase base,sp,sp,[]⟩]

theorem validate_path (h : Intact c u) (pc : u.pc = base + 64#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (validateTrace base u.sp) (runDecoded (prepareValidate ++ [validateCall]) u) ∧
    Allowed rom base s size (validateTrace base u.sp) := by
  constructor
  · have effect := prepare_validate_effect u
    have head := straight validate_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (validateReady u).pc = base + BitVec.ofNat 64 80 := by
      change u.pc + 16#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute validateCall (validateReady u) =
        ((validateReady u).writeReg64 .lr (base + 84#64)).setPC (validateBase base) := by
      rw [validateCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump validate_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareValidate u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64) u.sp,straightObs (u.pc + 4#64 + 4#64 + 4#64) u.sp] := rfl
    have final : instructionObservation validateCall (validateReady u) =
        ⟨base + 80#64,validateBase base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute validateCall (validateReady u)).pc _ (execute validateCall (validateReady u)).sp _ = _
      rw [edge]
      rfl
    rw [trace,final,pc] at path
    simp only [BitVec.add_assoc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [validateTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact c.fetch 64 (by decide) (base + 64#64 + 4#64) u.sp
    · exact c.fetch 68 (by decide) (base + 68#64 + 4#64) u.sp
    · exact c.fetch 72 (by decide) (base + 72#64 + 4#64) u.sp
    · exact c.fetch 76 (by decide) (base + 76#64 + 4#64) u.sp
    · exact c.fetch 80 (by decide) (validateBase base) u.sp

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
