import Proofs.AES128GHASH.RISCV64.FullReplay

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)

private def scalarGhash (op : Crypto.RISCV64.Op) (width : Nat) : GhashOp :=
  .aes (.core (Crypto.Poly1305.RISCV64.scalar op width))

private theorem octet_ops (src ptr temp : Reg) (off : Addr) (i : Nat) :
    (storeOctetCode src ptr temp off i).map GhashOp.aes =
    [scalarGhash (.srli temp src (BitVec.ofNat 6 (56 - 8 * i))) 4,
      scalarGhash (.store .byte temp ptr (off + BitVec.ofNat 64 i)) 4] := rfl

private theorem octet_store_grant (s : CPU) (src ptr temp : Reg) (off : Addr) (i : Nat)
    (different : ptr ≠ temp)
    (write : (Access.write (s.reg ptr + off + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    OperandGrants ((storeOctetCode src ptr temp off i).map GhashOp.aes) s := by
  let shifted := (scalarGhash (.srli temp src (BitVec.ofNat 6 (56 - 8 * i))) 4).step s
  have address : shifted.reg ptr = s.reg ptr := by
    change ((s.advance 4).put temp (s.reg src >>> (BitVec.ofNat 6 (56 - 8 * i)).toNat)).reg ptr = s.reg ptr
    by_cases zero : ptr = 0
    · subst ptr
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp only [Crypto.RISCV64.reg_put, if_neg zero, if_neg different, Crypto.RISCV64.reg_advance]
  rw [octet_ops]
  refine ⟨rfl, ?_, trivial⟩
  change ((Access.write (shifted.reg ptr + (off + BitVec.ofNat 64 i)) .byte).permitted shifted.mem && true) = true
  rw [address, ← BitVec.add_assoc, show shifted.mem = s.mem from rfl]
  exact Bool.and_eq_true_iff.mpr ⟨write, rfl⟩

theorem stores_grants (s : CPU) (src ptr temp : Reg) (off : Addr) (n : Nat)
    (size : n ≤ 8) (different : ptr ≠ temp) (source : src ≠ temp) (nonzero : temp ≠ 0#5)
    (write : ∀ i < n, (Access.write (s.reg ptr + off + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    OperandGrants ((storeOctets src ptr temp off n).map GhashOp.aes) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [storeOctets, operand_grants_map_append]
    refine ⟨ih (by omega) (fun i hi => write i (by omega)), ?_⟩
    let mid := runDecoded (storeOctets src ptr temp off n) s
    have prev := store_octets_effect s src ptr temp off n (by omega) nonzero source different
    have ptrFixed : mid.reg ptr = s.reg ptr := prev.pointer
    apply octet_store_grant mid _ _ _ _ _ different
    rw [ptrFixed]
    have permitted := grant_after ((storeOctets src ptr temp off n).map GhashOp.aes) s _ (write n (by omega))
    rwa [map_run] at permitted

private theorem output_grants (s : CPU)
    (write : ∀ i < 16, (Access.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    OperandGrants (writeResult.map GhashOp.aes) s := by
  unfold writeResult
  rw [operand_grants_map_append]
  constructor
  · apply stores_grants _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    intro i inside
    change (Access.write (s.reg 10#5 + 0#64 + BitVec.ofNat 64 i) .byte).permitted s.mem = true
    rw [BitVec.add_zero]
    exact write i (by omega)
  · let first := runDecoded (storeOctets 14 10 31 0 8) s
    have same : first.reg 10#5 = s.reg 10#5 :=
      (store_octets_effect s 14#5 10#5 31#5 0 8 (by decide) (by decide) (by decide) (by decide)).pointer
    apply stores_grants first _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    intro i inside
    change (Access.write (first.reg 10#5 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) .byte).permitted first.mem = true
    rw [same, BitVec.add_assoc, ← BitVec.ofNat_add]
    have use := grant_after ((storeOctets 14 10 31 0 8).map GhashOp.aes) s _ (write (8 + i) (by omega))
    rwa [map_run] at use

private theorem leave_ops :
    stackLeave.map GhashOp.aes = [scalarGhash (.load .double 8 2 16) 2,
      scalarGhash (.load .double 9 2 24) 2, scalarGhash (.addi 2 2 32) 2, scalarGhash .ret 2] := rfl

private theorem leave_grants (s : CPU)
    (a : (Access.read (s.reg 2#5 + 16#64) .double).permitted s.mem = true)
    (b : (Access.read (s.reg 2#5 + 24#64) .double).permitted s.mem = true) :
    OperandGrants (stackLeave.map GhashOp.aes) s := by
  let first := (scalarGhash (.load .double 8 2 16) 2).step s
  have sp : first.reg 2#5 = s.reg 2#5 := by
    change ((s.advance 2).put 8#5 (s.mem.read64 (s.reg 2#5 + 16#64))).reg 2#5 = _
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false]
  rw [leave_ops]
  refine ⟨?_, ?_, rfl, rfl, trivial⟩
  · change ((Access.read (s.reg 2#5 + 16#64) .double).permitted s.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨a, rfl⟩
  · change ((Access.read (first.reg 2#5 + 24#64) .double).permitted first.mem && true) = true
    rw [sp, show first.mem = s.mem from rfl]
    exact Bool.and_eq_true_iff.mpr ⟨b, rfl⟩

private theorem write_links :
    checkMemoryFragment 0x252 (writeResult.map GhashOp.aes) = true := by decide +kernel

private theorem leave_links :
    checkMemoryFragment 0x2d2 (stackLeave.map GhashOp.aes) = true := by decide +kernel

attribute [local irreducible] runDecoded finishBody

set_option maxRecDepth 8192 in
theorem replay_finish {base : Addr} {s : CPU} (pc : s.pc = base + 0x132#64)
    (code : loaded base s) (grants : CodeGrants imageBytes base s)
    (empty : count s = 0#64)
    (output : ∀ i < 16, (Access.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (saved8 : (Access.read (s.reg 2#5 + 16#64) .double).permitted s.mem = true)
    (saved9 : (Access.read (s.reg 2#5 + 24#64) .double).permitted s.mem = true) :
    ∃ events, Replay base s finishCode events (finishBody s) := by
  let ready := runDecoded emptyGate s
  let written := runDecoded writeResult ready
  have gateFree : (emptyGate.map GhashOp.aes).all GhashOp.fetchOnly = true := by decide +kernel
  have gate := replay_memory_fragment empty_gate_links pc code grants (register_grants gateFree s)
  rw [map_run] at gate
  have step : ready = {s with pc := s.pc + 288#64} := by
    change runDecoded emptyGate s = _
    rw [empty_gate_effect, if_pos empty]
  have writeAt : ready.pc = base + 0x252#64 := by
    have moved : ready.pc = s.pc + 288#64 := (congrArg CPU.pc step).trans rfl
    rw [moved, pc, BitVec.add_assoc]
    rfl
  have readyReg (r : Reg) : ready.reg r = s.reg r := (congrArg (fun cpu => cpu.reg r) step).trans rfl
  have readyWrite : ∀ i < 16, (Access.write (ready.reg 10#5 + BitVec.ofNat 64 i) .byte).permitted ready.mem = true := by
    intro i fit
    rw [readyReg]
    exact gate.keeps_grant _ (output i fit)
  obtain ⟨readyCode, readyGrant⟩ := gate.keeps_image code grants
  have store := replay_memory_fragment write_links writeAt readyCode readyGrant (output_grants ready readyWrite)
  rw [map_run] at store
  have writeEnd : written.pc = ready.pc + 128#64 := (write_result_effect ready).2.2.1
  have returnAt : written.pc = base + 0x2d2#64 := by
    rw [writeEnd, writeAt, BitVec.add_assoc]
    rfl
  have returnSP : written.reg 2#5 = s.reg 2#5 :=
    (write_result_keeps ready 2#5 (by decide)).trans (readyReg 2#5)
  have first : (Access.read (written.reg 2#5 + 16#64) .double).permitted written.mem = true := by
    rw [returnSP]
    exact (gate.append store).keeps_grant _ saved8
  have second : (Access.read (written.reg 2#5 + 24#64) .double).permitted written.mem = true := by
    rw [returnSP]
    exact (gate.append store).keeps_grant _ saved9
  obtain ⟨returnCode, returnGrant⟩ := store.keeps_image readyCode readyGrant
  have last := replay_memory_fragment leave_links returnAt returnCode returnGrant (leave_grants written first second)
  rw [map_run] at last
  unfold finishCode finishBody
  exact ⟨_, gate.append (store.append last)⟩

#print axioms replay_finish
end AES128GHASH.RV64
