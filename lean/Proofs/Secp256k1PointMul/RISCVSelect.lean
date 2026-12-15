import Proofs.Secp256k1PointMul.RISCVControl

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.RISCV64.Linked (Replay fragment_replay)

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

def cursorAt (i : Nat) : Addr := BitVec.ofNat 64 (8 * i)

def selectAddress (s : CPU) : Addr := s.reg 2#5 + s.reg 6#5

def selectOther (s : CPU) : Addr := selectAddress s + 96#64

structure Selected (s t : CPU) (i : Fin 12) (bit : Bool) : Prop where
  memory : t.mem = s.mem.write64 (selectAddress s)
    (s.mem.read64 (if bit then selectOther s else selectAddress s))
  cursor : t.reg 6#5 = cursorAt (i.val + 1)
  mask : t.reg 5#5 = s.reg 5#5
  frame : RegisterFrame s t
  counter : t.reg 19#5 = s.reg 19#5
  pc : t.pc = s.pc + (if i.val + 1 < 12 then 0#64 else 38#64)

private theorem cursor_next (i : Nat) : cursorAt i + 8#64 = cursorAt (i + 1) := by
  simp only [cursorAt, Nat.mul_succ, BitVec.ofNat_add]

private theorem cursor_test (i : Fin 12) :
    (cursorAt (i.val + 1)).ult 96#64 = decide (i.val + 1 < 12) := by
  revert i
  decide +kernel

private def selectBody (s : CPU) (word : Addr) : CPU :=
  let regs := (s.put 7#5 (selectAddress s)).put 28#5 (s.mem.read64 (selectAddress s))
  let regs := (regs.put 29#5
    ((s.mem.read64 (selectOther s) ^^^ s.mem.read64 (selectAddress s)) &&& s.reg 5#5)).put 28#5 word
  let regs := (regs.put 6#5 (s.reg 6#5 + 8#64)).put 30#5 96#64
  {regs.write (s.mem.write64 (selectAddress s) word) with pc := s.pc + 34#64}

private def selectedWord (s : CPU) : Addr :=
  s.mem.read64 (selectAddress s) ^^^
    ((s.mem.read64 (selectOther s) ^^^ s.mem.read64 (selectAddress s)) &&& s.reg 5#5)

private theorem select_native (s : CPU) :
    execute select s =
      let last := selectBody s (selectedWord s)
      if (s.reg 6#5 + 8#64).ult 96#64 then {last with pc := s.pc}
      else {last with pc := s.pc + 38#64} := by
  rw [select_exact]
  simp (config := {decide := true}) [execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.CPU.write, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    Crypto.RISCV64.Branch.taken, selectBody, selectedWord, selectAddress, selectOther,
    BitVec.add_assoc]

theorem select_effect (s : CPU) (i : Fin 12) (bit : Bool)
    (cursor : s.reg 6#5 = cursorAt i.val)
    (maskValue : s.reg 5#5 = if bit then -1#64 else 0#64) :
    Selected s (execute select s) i bit := by
  have value : selectedWord s = s.mem.read64 (if bit then selectOther s else selectAddress s) := by
    unfold selectedWord
    rw [maskValue]
    have result := select_word bit (s.mem.read64 (selectAddress s)) (s.mem.read64 (selectOther s))
    cases bit <;> simpa using result
  have cursorBits : s.regs[6] = cursorAt i.val := cursor
  rw [select_native, value, cursor, cursor_next, cursor_test]
  by_cases more : i.val + 1 < 12 <;>
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [more, selectBody, cursor, cursorBits, cursor_next,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write]

theorem select_grants (s : CPU)
    (left : (Access.read (selectAddress s) .double).permitted s.mem = true)
    (right : (Access.read (selectOther s) .double).permitted s.mem = true)
    (write : (Access.write (selectAddress s) .double).permitted s.mem = true) :
    DataGrants select s := by
  simpa (config := {decide := true}) [select_exact, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, selectAddress, selectOther, left, right, write] using
    And.intro left (And.intro right write)

theorem select_replay {base : Addr} {s : CPU} (w : Work base s) (pc : s.pc = base + 198#64)
    (left : (Access.read (selectAddress s) .double).permitted s.mem = true)
    (right : (Access.read (selectOther s) .double).permitted s.mem = true)
    (write : (Access.write (selectAddress s) .double).permitted s.mem = true) :
    Replay (imagesAt base) s (observations select s) (execute select s) :=
  fragment_replay (local_checked base).2.2.1 pc w.loaded (w.executable .main) (select_grants s left right write)

end Crypto.Secp256k1.PointMul.RISCV64
