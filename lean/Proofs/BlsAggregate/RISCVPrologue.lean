import Proofs.BlsAggregate.RISCVEntry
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

private def save (locals : Nat) (slot : FrameSlot) : Op :=
  scalar (.store .double slot.register 2#5 (savedOffset locals slot)) 4

private theorem save_data (s : CPU) (locals : Nat) (slots : List FrameSlot)
    (grant : ∀ slot ∈ slots, (Access.write (s.reg 2#5 + savedOffset locals slot) .double).permitted s.mem = true) :
    DataGrants (slots.map (save locals)) s := by
  apply DataGrants.of_fixed_operands _ _ [2#5]
  · constructor
    · intro op hit a found
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hit
      obtain rfl := Option.some.inj found
      exact List.mem_cons_self
    · intro op hit r member
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hit
      rintro h
      cases h
  · intro op hit a found
    obtain ⟨slot, here, rfl⟩ := List.mem_map.mp hit
    obtain rfl := Option.some.inj found
    exact grant slot here

theorem save_grants (s : CPU) (canWrite : ∀ j : Fin 13,
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) .double).permitted s.mem = true) :
    DataGrants saveCode s := by
  let reserve : Op := scalar (.addi 2#5 2#5 (-976#64)) 4
  let ready := reserve.step s
  have stack : ready.reg 2#5 = reservedStack s 864 := by
    change ((s.advance 4).put 2#5 (s.reg 2#5 + (-BitVec.ofNat 64 (864 + 112)))).reg 2#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, reservedStack, BitVec.sub_eq_add_neg]
  change DataGrants (reserve :: frameSlots.map (save 864)) s
  refine ⟨rfl, save_data ready 864 frameSlots ?_⟩
  intro slot inside
  rw [stack]
  have bounds : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  have addr : Crypto.Poly1305.RISCV64.reservedStack s 864 + Crypto.Poly1305.RISCV64.savedOffset 864 slot =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * slot.index) := by
    unfold Crypto.Poly1305.RISCV64.savedOffset
    rw [BitVec.ofNat_add]
    change s.reg 2#5 - 976#64 + (864#64 + BitVec.ofNat 64 (8 * slot.index)) = _
    bv_omega
  rw [addr]
  exact canWrite ⟨slot.index, bounds _ inside⟩

theorem capture_prologue_explicit :
    saveCode = scalar (.addi 2 2 (-976#64)) 4 ::
      frameSlots.map (fun slot => scalar (.store .double slot.register 2 (savedOffset 864 slot))
        4) := by decide +kernel


theorem capture_grants (s : CPU) (canWrite : ∀ j : Fin 13,
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) .double).permitted s.mem = true)
    (lo : (Access.read (listBase s + 8#64) .double).permitted (saved s).mem = true)
    (hi : (Access.read (listBase s + 16#64) .double).permitted (saved s).mem = true) :
    DataGrants capture s := by
  rw [capture_bytes,data_grants_append,data_grants_append]
  refine ⟨⟨save_grants s canWrite,?_⟩,⟨rfl,trivial⟩⟩
  have src : (saved s).regs[10] = listBase s := (save_effect s).input
  change DataGrants pointers (saved s)
  simpa (config := {decide := true}) [pointers,DataGrants,Op.accesses,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,src] using And.intro lo hi

theorem capture_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (input : listBase s = listBase t) :
    observations capture s = observations capture t := by
  rw [capture_bytes]
  have key : s.regs[10] = t.regs[10] := input
  have stack : s.regs[2] = t.regs[2] := sp
  simp (config := {decide := true}) [capture_prologue_explicit, frameSlots, savedOffset,
    pointers,emptyGate, observations, Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
     Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    pc,stack,key]

#print axioms save_grants
#print axioms capture_prologue_explicit
#print axioms capture_grants
#print axioms capture_public

end Crypto.BlsAggregate.RISCV64
