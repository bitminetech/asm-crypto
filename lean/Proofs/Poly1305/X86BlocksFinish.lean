import Proofs.Poly1305.X86Blocks

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState)
open Crypto.X86_64 (byteView byteView_write64)

def accumulatorDigit (s : Cpu) (i : Nat) : Word :=
  if i = 0 then s.regs.get .r8 else if i = 1 then s.regs.get .r9 else s.regs.get .r10

private def storeDigit (s : Cpu) (off : Word) (r : GPR) (len : Nat) : Cpu :=
  { s with
    mem := s.mem.writeSize .q (s.regs.get .rdi + off) (s.regs.get r)
    rip := s.rip + BitVec.ofNat 64 len }

private theorem store_digit_step (s : Cpu) (off : Word) (r : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (stateOperand off) (.reg r), len⟩ s = storeDigit s off r len := by
  rw [step_mov _ _ _ _ live rfl rfl]
  simp [storeDigit, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip,
    fromReg, stateOperand, Ea.addr, Ea.offset, Value.trunc_q, BitVec.add_comm]

set_option maxHeartbeats 3500000 in
theorem blocks_store (s : Cpu) (live : s.ms = none) :
    let stored := execute blocksStore s
    byteView stored.mem = Crypto.HMACSHA256.ARM64.writeWords (byteView s.mem) (s.regs.get .rdi)
      (accumulatorDigit s) 3 ∧ stored.regs = s.regs ∧ stored.ms = none ∧ stored.rip = s.rip + 11#64 := by
  let one := storeDigit s 0#64 .r8 3
  let two := storeDigit one 8#64 .r9 4
  let three := storeDigit two 16#64 .r10 4
  have a : X86.step ⟨.mov .q (stateOperand 0#64) (.reg .r8), 3⟩ s = one :=
    store_digit_step _ _ _ _ live
  have b : X86.step ⟨.mov .q (stateOperand 8#64) (.reg .r9), 4⟩ one = two :=
    store_digit_step _ _ _ _ live
  have c : X86.step ⟨.mov .q (stateOperand 16#64) (.reg .r10), 4⟩ two = three :=
    store_digit_step _ _ _ _ live
  have actual : execute blocksStore s = three := by
    simp only [blocksStore, execute, List.foldl_cons, List.foldl_nil, a, b, c]
  dsimp only
  rw [actual]
  simp [one, two, three, storeDigit, accumulatorDigit, byteView_write64, Crypto.HMACSHA256.ARM64.writeWords, live,
    BitVec.add_assoc]

def statusSet (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64}

theorem blocks_status_step (s : Cpu) (live : s.ms = none) :
    step blocksStatus s = statusSet s := by
  simp (config := {decide := true}) [blocksStatus, step, Cpu.stopped, live, Op.lockIllegal, statusSet, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.trunc, Value.writeView]

private theorem run_append (a b : List Instr) (c : Cpu) : execute (a ++ b) c = X86.run b (execute a c) := by
  simp only [execute, X86.run, List.foldl_append]

attribute [local irreducible] blocksStore restoredState returnCode execute

set_option maxHeartbeats 3800000 in
theorem finish_blocks (s : Cpu) (live : s.ms = none)
    (valid : canonical (s.mem.readSize .q (s.regs.get .rsp + 72#64)) = true)
    (separate : ∀ i < 3, ∀ j k : Fin 8,
      s.regs.get .rsp + 72#64 + BitVec.ofNat 64 j.val ≠
        s.regs.get .rdi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val) :
    let stored := execute blocksStore s
    execute blocksFinish s = restoredState (statusSet stored) 24#64 4 := by
  let p := s.regs.get .rdi
  let digit := accumulatorDigit s
  let stored := execute blocksStore s
  obtain ⟨storeMem, storeRegs, storeLive, _⟩ := blocks_store s live
  have kept (m : Arm64.Memory) (i : Nat) (hi : i < 3) : (m.write64 (p + BitVec.ofNat 64 (8 * i)) (digit i)).read64
      (s.regs.get .rsp + 72#64) = m.read64 (s.regs.get .rsp + 72#64) :=
    Crypto.Keccak256.readWord_write_outside _ _ _ _ (separate i hi)
  have retWord : stored.mem.readSize .q (stored.regs.get .rsp + 24#64 + 48#64) =
      s.mem.readSize .q (s.regs.get .rsp + 72#64) := by
    rw [storeRegs, BitVec.add_assoc, show (24#64 + 48#64 : Word) = 72#64 by decide,
      Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_read64, storeMem]
    change ((((byteView s.mem).write64 (p + BitVec.ofNat 64 (8 * 0)) (digit 0)).write64
      (p + BitVec.ofNat 64 (8 * 1)) (digit 1)).write64 (p + BitVec.ofNat 64 (8 * 2)) (digit 2)).read64
      (s.regs.get .rsp + 72#64) = _
    rw [kept _ 2 (by decide), kept _ 1 (by decide), kept _ 0 (by decide)]
  have returnTarget : canonical (stored.mem.readSize .q (stored.regs.get .rsp + 24#64 + 48#64)) = true := by
    rw [retWord]
    exact valid
  have link : canonical ((statusSet stored).mem.readSize .q ((statusSet stored).regs.get .rsp + 24#64 + 48#64)) = true := by
    simpa (config := {decide := true}) [statusSet, Regs.get_set_ne] using returnTarget
  rw [blocksFinish, run_append]
  change X86.run (returnCode 24#64 4) (step blocksStatus stored) = _
  rw [blocks_status_step _ storeLive]
  exact Crypto.HMACSHA256.X86_64.return_run _ 24#64 4 storeLive link

end Crypto.Poly1305.X86_64
