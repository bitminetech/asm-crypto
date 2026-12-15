import Proofs.Secp256k1LiftX.X86Stage
import Proofs.Secp256k1LiftX.X86Compute

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 175000

open Crypto.X86_64.Linked (LinkedReplay)

def inputBytes (s : Cpu) := bytesAt (byteView s.mem) (inputBuffer s).base

def agrees (s : Cpu) (code : BitVec 64) (m : Arm64.Memory) : Prop :=
  match reference (inputBytes s) with
  | none => code = 5#64
  | some expected => code = 0#64 ∧ pointBytes m (outputBuffer s).base = expected

structure Result (base : BitVec 64) (s t : Cpu) : Prop where
  regs : Registers base s t
  frame : (storage base s).Frame (byteView t.mem) (byteView s.mem) (byteView (opened s).mem)
  next : t.rip = base + 563#64
  value : agrees s (t.regs.get .rax) (byteView t.mem)

theorem tag_iff (tag : BitVec 8) :
    (UInt8.ofBitVec tag = 2 ∨ UInt8.ofBitVec tag = 3) ↔ accepted tag := by
  change (UInt8.ofBitVec tag = UInt8.ofBitVec 2#8 ∨ UInt8.ofBitVec tag = UInt8.ofBitVec 3#8) ↔ _
  exact or_congr ⟨fun h => congrArg UInt8.toBitVec h,congrArg UInt8.ofBitVec⟩
    ⟨fun h => congrArg UInt8.toBitVec h,congrArg UInt8.ofBitVec⟩

local instance (s : Cpu) : Decidable (validRoot s) := by unfold validRoot; infer_instance

theorem reference_input (s : Cpu) :
    reference (inputBytes s) =
      if accepted (keyTag s) ∧ keyX s < prime ∧ validRoot s then
        some (output (xMont (keyX s)) (chosen (UInt8.ofBitVec (keyTag s)) (keyX s))) else none := by
  unfold inputBytes
  rw [reference_at_bytes]
  change evaluate (UInt8.ofBitVec (keyTag s)) (keyX s) = _
  unfold evaluate
  split <;> split
  · rfl
  · rename_i ok bad
    exact (bad ⟨(tag_iff _).mp ok.1,ok.2⟩).elim
  · rename_i bad ok
    exact (bad ⟨(tag_iff _).mpr ok.1,ok.2⟩).elim
  · rfl

theorem rejected {s : Cpu} {code : BitVec 64} {m : Arm64.Memory}
    (bad : ¬(accepted (keyTag s) ∧ keyX s < prime ∧ validRoot s)) (status : code = 5#64) :
    agrees s code m := by
  unfold agrees
  rw [reference_input,if_neg bad]
  exact status

attribute [local irreducible] agrees reference validRoot keyX keyTag

theorem Computed.result {base : BitVec 64} {s t : Cpu} (post : Computed base s t)
    (tag : accepted (keyTag s)) (small : keyX s < prime) : Result base s t := by
  refine ⟨post.regs,post.frame,post.next,?_⟩
  refine Or.elim (Classical.em (validRoot s)) (fun valid => ?_) (fun invalid => ?_)
  · unfold agrees
    have ok : accepted (keyTag s) ∧ keyX s < prime ∧ validRoot s := ⟨tag,small,valid⟩
    rw [reference_input,if_pos ok]
    exact post.success valid
  · exact rejected (s := s) (fun h => invalid h.2.2) (post.failure invalid)

end Crypto.Secp256k1.LiftX.X86_64
