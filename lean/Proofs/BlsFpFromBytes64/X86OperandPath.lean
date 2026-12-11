import Proofs.BlsFpFromBytes64.X86FramePath
import Proofs.BlsFpFromBytes64.X86Windows
import Proofs.KzgFrFromDigest.X86Trace

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte dataAccesses)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.Kzg.FrFromDigest.X86_64 (DataGrants observe fromAddresses grants_of_observes reverse_effect)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord saveWord execute_append)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

def operandData (s : Cpu) (i : Nat) : List (List DataAccess) :=
  [[⟨false, s.regs.get .rdi + BitVec.ofNat 64 (56 - 8 * i), 8⟩], [],
   [⟨true, s.regs.get .rsp + BitVec.ofNat 64 (8 * i), 8⟩]]

set_option maxHeartbeats 2500000 in
private theorem observe_word (s : Cpu) (source target n k : Nat) (live : s.ms = none) :
    observe ([loadOperand source n, ⟨.bswap .q .rax, 3⟩, saveWord .rsp (BitVec.ofNat 64 target) .rax k]) s =
      some (fromAddresses ([loadOperand source n, ⟨.bswap .q .rax, 3⟩, saveWord .rsp (BitVec.ofNat 64 target) .rax k]) s.rip
        [[⟨false, s.regs.get .rdi + BitVec.ofNat 64 source, 8⟩], [],
         [⟨true, s.regs.get .rsp + BitVec.ofNat 64 target, 8⟩]]) := by
  change observe [loadOperand source n, ⟨.bswap .q .rax, 3⟩,
    saveWord .rsp (BitVec.ofNat 64 target) .rax k] s = _
  simp only [observe, load_effect _ _ _ live, reverse_effect, live]
  simp (config := {decide := true}) [localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, Crypto.X86_64.operandAccess,
    loadOperand, saveWord, fromReg, Ea.addr, Ea.offset, fromAddresses,
    Regs.get_set_ne, Regs.get_set_same]

set_option maxHeartbeats 2500000 in
theorem observe_limb (s : Cpu) (i : Nat) (live : s.ms = none) :
    observe (loadLimb i) s = some (fromAddresses (loadLimb i) s.rip (operandData s i)) :=
  observe_word s (56 - 8 * i) (8 * i) _ _ live

theorem local_valid {base : Val} (c : Invocation profile base) : (localArea c.cpu).Valid :=
  regionSlice_valid _ 64 144 c.stackValid (by change _ ≤ 264; decide)

theorem local_write {base : Val} (c : Invocation profile base) : CanWrite (localArea c.cpu) c.authority :=
  fun p hp => c.writeStack p (regionSlice_inside _ 64 144 c.stackValid (by change _ ≤ 264; decide) p hp)

theorem operand_grants {base : Val} (c : Invocation profile base) (s : Cpu) (i : Fin 8)
    (live : s.ms = none) (src : s.regs.get .rdi = (input c.cpu).base)
    (sp : s.regs.get .rsp = (localArea c.cpu).base) :
    DataGrants c.authority (loadLimb i) s := by
  apply grants_of_observes (observe_limb s i live)
  intro e member a part p inside
  simp only [loadLimb, fromAddresses, operandData, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · obtain rfl : a = ⟨false, s.regs.get .rdi + BitVec.ofNat 64 (56 - 8 * i.val), 8⟩ := by
      simpa only [List.mem_singleton] using part
    rw [src] at inside
    exact read_window c.inputValid c.readInput _ _ (by change _ ≤ 64; omega) _ inside
  · exact False.elim (List.not_mem_nil part)
  · obtain rfl : a = ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val), 8⟩ := by
      simpa only [List.mem_singleton] using part
    rw [sp] at inside
    exact write_window (local_valid c) (local_write c) _ _ (by change _ ≤ 144; have := i.isLt; omega) _ inside

theorem load_grants {base : Val} (c : Invocation profile base) (s : Cpu) (n : Nat) (fits : n ≤ 8)
    (live : s.ms = none) (src : s.regs.get .rdi = (input c.cpu).base)
    (sp : s.regs.get .rsp = (localArea c.cpu).base) :
    DataGrants c.authority ((List.range n).flatMap loadLimb) s := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      grants_append, staged_limbs_effect _ _ live]
    have currLive : (operandsAfter s n).ms = none := (operands_live s n).trans live
    have currSrc : (operandsAfter s n).regs.get .rdi = (input c.cpu).base := (operands_source s n).trans src
    have currSp : (operandsAfter s n).regs.get .rsp = (localArea c.cpu).base := (operands_stack s n).trans sp
    exact ⟨ih (by omega), operand_grants c (operandsAfter s n) ⟨n, by omega⟩ currLive currSrc currSp⟩

end Crypto.BlsFpFromBytes64.X86_64
