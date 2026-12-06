import Proofs.SHA512Block.RISCV64RoundGroup

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Memory Width)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)

structure ReadCursor where
  table : Addr
  message : Addr
  memory : Memory

def cursor (s : CPU) : ReadCursor := ⟨s.reg 24#5, s.reg 25#5, s.mem⟩

def ReadCursor.advance (c : ReadCursor) : ReadCursor :=
  {c with table := c.table + 8#64, message := c.message + 8#64}

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem words_cursor (s : CPU) :
    cursor (execute roundWords s) = (cursor s).advance := by
  simp (config := {decide := true}) only [cursor, ReadCursor.advance, roundWords, execute,
    List.foldl_cons, List.foldl_nil, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, ↓reduceIte]
  rfl

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem arith_cursor (s : CPU) :
    cursor (execute roundSigma1 s) = cursor s ∧
      cursor (execute roundChoose s) = cursor s ∧
      cursor (execute roundSigma0 s) = cursor s ∧
      cursor (execute roundMajority s) = cursor s := by
  simp (config := {decide := true}) only [cursor, roundSigma1, roundChoose, roundSigma0, roundMajority,
    execute, List.foldl_cons, List.foldl_nil, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, ↓reduceIte,
    and_self]

theorem firstRound_cursor (s : CPU) : cursor (execute firstRound s) = (cursor s).advance := by
  simp only [firstRound, execute_append, (arith_cursor _).2.2.2, (arith_cursor _).2.2.1,
    (arith_cursor _).2.1, (arith_cursor _).1, words_cursor]

private theorem working_cursor {f : RegisterRenaming} {s t : CPU} (h : RegisterView f s t)
    (table : f.toReg 24#5 = 24) (message : f.toReg 25#5 = 25) : cursor t = cursor s := by
  have baseK : t.reg 24#5 = s.reg 24#5 := by simpa only [table] using h.regs 24#5
  have baseW : t.reg 25#5 = s.reg 25#5 := by simpa only [message] using h.regs 25#5
  rw [cursor, cursor, baseK, baseW, h.memory]


theorem round_cursor (k : Nat) (s : CPU) :
    cursor (execute (roundOps k) s) = (cursor s).advance := by
  let f := roleRotation k
  let view := reindexed_view f s
  have ran := view.execute firstRound (by decide +kernel)
  have table : f.toReg 24#5 = 24 := rotateRoles_constant k
  have message : f.toReg 25#5 = 25 := rotateRoles_message k
  change cursor (execute (firstRound.map (rename f.toReg)) s) = _
  rw [working_cursor ran table message, firstRound_cursor, ← working_cursor view table message]

end Crypto.SHA512Block.RISCV64
