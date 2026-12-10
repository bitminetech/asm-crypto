import Proofs.BlsG1Neg.X86Profiles
import Proofs.BlsG1Neg.X86Prefix
import Proofs.BlsG1Neg.X86CopyMemory

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Neg.X86_64 (address address_effect copyWord copy_sequence copySequence copiedMemory)

def stageStart (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rcx (s.regs.get .rbx + 48#64)).set .rdx (s.regs.get .rsp + 0#64)
    rip := s.rip + 8#64}

theorem stage_start_effect (s : Cpu) (live : s.ms = none) :
    execute [address .rcx .rbx 48 4, address .rdx .rsp 0 4] s = stageStart s := by
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [address_effect _ .rcx .rbx 48 4 live, address_effect _ .rdx .rsp 0 4 (by exact live)]
  simp (config := {decide := true}) [stageStart, Regs.get_set_ne, BitVec.add_assoc]

structure StagedOutcome (s t : Cpu) : Prop where
  memory : t.mem = Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem (s.regs.get .rbx + 48#64) (s.regs.get .rsp)
  pc : t.rip = s.rip + 92#64
  live : t.ms = none
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

theorem staged_copy (s : Cpu) (live : s.ms = none) :
    StagedOutcome s (execute stagedCopy s) := by
  let ready := stageStart s
  have run := copy_sequence 6 ready live
  have src : ready.regs.get .rcx = s.regs.get .rbx + 48#64 := by
    simp (config := {decide := true}) [ready, stageStart, Regs.get_set_ne, Regs.get_set_same]
  have dst : ready.regs.get .rdx = s.regs.get .rsp := by
    simp [ready, stageStart, Regs.get_set_same]
  rw [stagedCopy, show (List.replicate 6 copyWord).flatten = copySequence 6 by rfl,
    execute_append, stage_start_effect s live]
  refine ⟨?_, ?_, run.live, ?_⟩
  · exact run.memory.trans (congrArg₂ (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem) src dst)
  · simpa [ready, stageStart, BitVec.add_assoc] using run.pc
  · intro r a c d
    exact (run.kept r a c d).trans
      ((Regs.get_set_ne _ _ _ _ (Ne.symm d)).trans (Regs.get_set_ne _ _ _ _ (Ne.symm c)))

theorem staged_copy_bytes (s : Cpu) (live : s.ms = none)
    (srcValid : (Crypto.BlsG1Neg.copyRegion (s.regs.get .rbx + 48#64) 6).Valid)
    (dstValid : (Crypto.BlsG1Neg.copyRegion (s.regs.get .rsp) 6).Valid)
    (separate : (Crypto.BlsG1Neg.copyRegion (s.regs.get .rbx + 48#64) 6).Disjoint
      (Crypto.BlsG1Neg.copyRegion (s.regs.get .rsp) 6)) :
    Crypto.X86_64.byteView (execute stagedCopy s).mem =
      Crypto.HMACSHA256.ARM64.writeWords (Crypto.X86_64.byteView s.mem) (s.regs.get .rsp)
        (fun i => (Crypto.X86_64.byteView s.mem).read64
          (s.regs.get .rbx + 48#64 + BitVec.ofNat 64 (8 * i))) 6 := by
  rw [(staged_copy s live).memory]
  exact Crypto.BlsG1Neg.X86_64.copied_words_memory 6 s.mem _ _ srcValid dstValid separate

#print axioms staged_copy_bytes
#print axioms staged_copy
end Crypto.BlsG1Neg.X86Profiles
