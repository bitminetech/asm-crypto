import Proofs.BlsAggregate.RISCVRestore
import Proofs.AES128CTR.RISCV64CallerData

namespace Crypto.BlsAggregate.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants data_grants_append)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.HMACSHA256.RISCV64 (FrameSlot)
open Crypto.Poly1305.RISCV64 (reservedStack)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000


open Crypto.Poly1305.RISCV64 (frame_slot_registers)

private def reload (slot : FrameSlot) : Op := scalar (.load .double slot.register 2#5 (savedOffset 864 slot)) 4

theorem restore_explicit : restore = frameSlots.map reload ++
    [scalar (.addi 2 2 976) 4, scalar .ret 2] := by decide +kernel

private theorem reload_data (s : CPU) (slots : List FrameSlot)
    (member : ∀ slot ∈ slots, slot ∈ frameSlots)
    (grant : ∀ slot ∈ slots, (Access.read (s.reg 2#5 + savedOffset 864 slot) .double).permitted s.mem = true) :
    DataGrants (slots.map reload) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot tail ih =>
    let u := (reload slot).step s
    have noStack := (frame_slot_registers slot (member slot List.mem_cons_self)).2
    have sp : u.reg 2#5 = s.reg 2#5 := by
      change ((s.advance 4).put slot.register (s.mem.read64 (s.reg 2#5 + savedOffset 864 slot))).reg 2#5 = _
      simp [Crypto.RISCV64.reg_put, Ne.symm noStack]
    refine ⟨?_,ih u (fun a h => member a (List.mem_cons_of_mem _ h)) ?_⟩
    · simpa (config := {decide := true}) [reload,scalar,Op.accesses,Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses] using grant slot List.mem_cons_self
    · intro a ha
      rw [sp]
      exact grant a (List.mem_cons_of_mem _ ha)

theorem reload_grants (s : CPU)
    (canRead : ∀ i : Fin 13, (Access.read
      (s.reg 2#5 + 864#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true) :
    DataGrants restore s := by
  rw [restore_explicit,data_grants_append]
  refine ⟨reload_data s frameSlots (fun _ h => h) ?_,rfl,rfl,trivial⟩
  intro slot h
  have bounds : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  rw [savedOffset,BitVec.ofNat_add,← BitVec.add_assoc]
  exact canRead ⟨_,bounds slot h⟩

theorem restore_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations restore s = observations restore t := by
  rw [restore_explicit]
  have stack : s.regs[2] = t.regs[2] := sp
  simp (config := {decide := true}) [reload, frameSlots, savedOffset,
    observations, Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
     Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    pc,stack]

#print axioms restore_explicit
#print axioms reload_grants
#print axioms restore_public

end Crypto.BlsAggregate.RISCV64
