import Proofs.AES128CTR.RISCV64EncryptRounds
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (region_store_delta write64_cells_outside)

def encryptForwardEntry (s : CPU) : CPU := encryptForwardCall.step (runDecoded encryptForwardArguments s)
def encryptInverseEntry (s : CPU) : CPU := encryptInverseCall.step (runDecoded encryptInverseArguments s)

structure EncryptTransposeCall (s out : CPU) (data schedule link pc direction : BitVec 64) (inverse : Bool) : Prop where
  cursor : out.pc = pc
  returnAddress : out.reg 1#5 = link
  sp : out.reg 2#5 = s.reg 2#5
  buffer : out.reg 10#5 = data
  mode : out.reg 11#5 = direction
  key : out.reg 9#5 = schedule
  savedBuffer : out.reg 18#5 = data
  memory : out.mem = s.mem

set_option maxRecDepth 8192 in
theorem encrypt_forward_call_effect (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0x1c) :
    EncryptTransposeCall s (encryptForwardEntry s) (s.reg 11#5) (s.reg 10#5) (encryptPC base 0x2e)
      (base + BitVec.ofNat 64 bitsliceOffset) (bitsliceDirectionAddress base false) false := by
  have next : s.pc + 14#64 = encryptPC base 0x2a := by rw [pc]; exact encrypt_pc_plus base 0x1c 14
  have resume : s.pc + 14#64 + 4#64 = encryptPC base 0x2e := by rw [next]; exact encrypt_pc_plus base 0x2a 4
  unfold encryptForwardEntry encryptForwardCall
  rw [encrypt_forward_arguments_effect, aes_call_effect]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · change s.pc + 14#64 + 0x86#64 = _
    rw [next, encryptPC, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.1
  all_goals
    change ((((s.advance 14).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put 10#5
      (s.reg 11#5) |>.put 11#5 (s.pc + 6#64 + 0x1000#64 + (-0xaa#64)) |>.put 1#5 (s.pc + 14#64 + 4#64)).reg _ = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, resume]
  rw [pc, encryptPC, bitsliceDirectionAddress]
  simp only [BitVec.add_assoc]
  congr 1

set_option maxRecDepth 8192 in
theorem encrypt_inverse_call_effect (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0x82) :
    EncryptTransposeCall s (encryptInverseEntry s) (s.reg 18#5) (s.reg 9#5) (encryptPC base 0x90)
      (base + BitVec.ofNat 64 bitsliceOffset) (bitsliceDirectionAddress base true) true := by
  have next : s.pc + 10#64 = encryptPC base 0x8c := by rw [pc]; exact encrypt_pc_plus base 0x82 10
  have resume : s.pc + 10#64 + 4#64 = encryptPC base 0x90 := by rw [next]; exact encrypt_pc_plus base 0x8c 4
  unfold encryptInverseEntry encryptInverseCall
  rw [encrypt_inverse_arguments_effect, aes_call_effect]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · change s.pc + 10#64 + 0x24#64 = _
    rw [next, encryptPC, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.2.2.2
  all_goals
    change (((s.advance 10).put 10#5 (s.reg 18#5)).put 11#5 (s.pc + 2#64 + 0x1000#64 + (-0x104#64))
      |>.put 1#5 (s.pc + 10#64 + 4#64)).reg _ = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, resume]
  rw [pc, encryptPC, bitsliceDirectionAddress]
  simp only [BitVec.add_assoc]
  congr 1

private theorem transpose_store_outside (m : Crypto.RISCV64.Memory) (data p : BitVec 64) (words : Words)
    (indices : List (Fin 8)) (outside : 64 ≤ (p - data).toNat) :
    (writeLanes m data words indices).cells p = m.cells p := by
  induction indices generalizing m with
  | nil => rfl
  | cons i tail ih =>
    have apart : 8 ≤ (p - mixLaneAddress data i).toNat :=
      region_store_delta _ _ _ _ _ (by have := i.isLt; omega) outside
    exact (ih _).trans (write64_cells_outside _ _ _ _ apart)

set_option maxRecDepth 8192 in
theorem encrypt_bitslice_call_effect (s ready : CPU) (data schedule link pc : BitVec 64) (inverse : Bool)
    {direction : BitVec 64} (call : EncryptTransposeCall s ready data schedule link pc direction inverse)
    (mode : ready.mem.read64 (ready.reg 11#5) = if inverse then 1#64 else 0#64)
    (apart : BitsliceLeafSeparation ready) (aligned : link.toNat % 2 = 0) :
    let out := executeBitslice ready
    readPlanesAt out data = (if inverse then unbitslice else bitslice) (readPlanesAt s data) ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = schedule ∧ out.reg 18#5 = data ∧ out.pc = link ∧
    (∀ p, 64 ≤ (p - data).toNat → 16 ≤ (p - leafStack s).toNat → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨memory, cursor, sp, _, preserved⟩ := bitslice_leaf_effect ready apart
  have packed : (executeBitslice ready).mem = writeLanes (leafMemory ready) data
      ((if inverse then unbitslice else bitslice) (readPlanesAt s data)) (List.finRange 8) := by
    rw [memory, mode, call.buffer, call.memory]
    have input : (fun i : Fin 8 => s.mem.read64 (laneAddress ready i)) = readPlanesAt s data := by
      unfold laneAddress readPlanesAt mixLaneAddress
      rw [call.buffer]
    rw [input]
    cases inverse <;> rfl
  refine ⟨?_, sp.trans call.sp, preserved.trans call.key, (bitslice_keeps_s2 ready).trans call.savedBuffer,
    ?_, ?_⟩
  · funext i
    unfold readPlanesAt
    rw [packed, write_lanes_agree]
    have lane := writeWords_word (leafMemory ready) data
      (fun j => ((if inverse then unbitslice else bitslice) (readPlanesAt s data)) (Fin.ofNat 8 j)) 8 i.val i.isLt (by decide)
    dsimp only at lane
    rw [show Fin.ofNat 8 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at lane
    exact lane
  · rw [cursor, call.returnAddress]
    exact aligned_link link aligned
  · intro p output stack
    rw [packed, transpose_store_outside _ _ _ _ _ output]
    have away : 16 ≤ (p - leafStack ready).toNat := by rw [leafStack, call.sp]; exact stack
    exact (writeWords_outside _ _ _ _ _ away).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) call.memory)

end Crypto.AES128CTR.RISCV64
