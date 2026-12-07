import Proofs.BlsG2Compress.RISCVAffineMemory
import Proofs.BlsFp2SignBit.Arithmetic

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance reg_zero)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.ARM64.Imported (read8_write8)

theorem head_memory (s : CPU) : (headEnd s).mem = (captured s).mem := by
  rw [headEnd, (mark_effect _).memory, (scan_finished _).memory, (scan_prepared _).memory]

private theorem reduce_z (m : Crypto.RISCV64.Memory) (p : Addr) :
    Crypto.BlsFp2SignBit.RISCV64.reduceWords m p 0#64 12 =
      (readLimbs m p).orReduce ||| (readLimbs m (p + 48#64)).orReduce := by
  simp only [Crypto.BlsFp2SignBit.RISCV64.reduceWords, readLimbs, Words.orReduce, BitVec.zero_or,
    BitVec.add_assoc, BitVec.or_assoc]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem head_mask {base : Addr} (c : Invocation base) : (headEnd c.cpu).reg 19#5 =
    if (Crypto.BlsG2Affine.decode (point c.cpu)).isInfinity then 192#64 else 128#64 := by
  have ctx := (context_initial c).advance (head_replay c)
  have lo := input_limbs c ctx 192 (by decide)
  have hi := input_limbs c ctx 240 (by decide)
  rw [head_memory] at lo hi
  have scan := scan_finished (captured c.cpu)
  have setup := scan_prepared (captured c.cpu)
  have cap := capture_effect c.cpu
  change (marked (scanned (scanReady (captured c.cpu)))).reg 19#5 = _
  rw [(mark_effect _).mask, scan.aggregate, setup.memory, setup.cursor, setup.acc, cap.input, reduce_z]
  rw [show c.cpu.reg 10#5 = (input c.cpu).base by rfl]
  have address : (input c.cpu).base + 192#64 + 48#64 = (input c.cpu).base + 240#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [address, lo, hi]
  apply if_congr ?_ rfl rfl
  rw [BitVec.or_eq_zero_iff, ← address]
  simp only [infinity_agrees _ c.canonical, decide_eq_true_eq]
  exact and_congr
    (Crypto.BlsFp2SignBit.zero_reduce (readLimbs c.cpu.mem ((input c.cpu).base + 192#64)))
    (Crypto.BlsFp2SignBit.zero_reduce (readLimbs c.cpu.mem ((input c.cpu).base + 192#64 + 48#64)))

def emitted (s : CPU) := execute emit s

def outputByte (s : CPU) : BitVec 8 :=
  ((s.mem.read8 (s.reg 18#5)).zeroExtend 64 ||| s.reg 19#5 |||
    (s.mem.read64 (s.reg 2#5 + 192#64) <<< 5)).setWidth 8

structure EmitFacts (s : CPU) : Prop where
  pc : (emitted s).pc = s.pc + 20#64
  stack : (emitted s).reg 2#5 = s.reg 2#5
  memory : (emitted s).mem = s.mem.write8 (s.reg 18#5) (outputByte s)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Crypto.RISCV64.Reg), (emitted s).reg r = s.reg r

set_option maxRecDepth 19680 in
set_option maxHeartbeats 4500000 in
theorem emit_effect (s : CPU) : EmitFacts s := by
  have reg3 : (emitted s).reg 3#5 = s.reg 3#5 := by
    simp (config := {decide := true}) [emitted, emit, insn, execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, reg_put, reg_advance, Crypto.RISCV64.reg_write]
  have reg4 : (emitted s).reg 4#5 = s.reg 4#5 := by
    simp (config := {decide := true}) [emitted, emit, insn, execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, reg_put, reg_advance, Crypto.RISCV64.reg_write]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [emitted, emit, insn, execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
      Crypto.RISCV64.pc_write, BitVec.add_assoc]
  · simp (config := {decide := true}) [emitted, emit, insn, execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, reg_put, reg_advance, Crypto.RISCV64.reg_write]
  · simp (config := {decide := true}) [emitted, emit, insn, execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, reg_put,
      reg_advance, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, BitVec.add_zero, outputByte]
  · intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact reg3
    · exact reg4

theorem frame_aligned {base : Addr} (c : Invocation base) : (frame c.cpu).base.toNat % 8 = 0 := by
  have ends := frame_base_end (c.cpu.reg 2#5) 1968 c.stackAvailable
  have aligned := c.alignedStack
  change (c.cpu.reg 2#5 - 1968#64).toNat % 8 = 0
  omega

private theorem emit_grants {base : Addr} (c : Invocation base) {s : CPU} (cursor : Cursor base c.cpu s 100)
    (ctx : Context c s) : DataGrants emit s := by
  have atSign : s.reg 2#5 + 192#64 = (frame c.cpu).base + BitVec.ofNat 64 1840 := by
    rw [cursor.stack]
    change c.cpu.reg 2#5 - 320#64 + 192#64 = c.cpu.reg 2#5 - 1968#64 + 1840#64
    bv_omega
  have word : (Access.read (s.reg 2#5 + 192#64) .double).permitted s.mem = true := by
    apply ctx.allowed
    rw [atSign]
    exact Crypto.BlsFp2Inverse.RISCV64.range_read (frame_valid c) (frame_aligned c) c.readFrame _
      (by decide) (by change 1840 + 8 ≤ 1968; decide)
  have first : (output c.cpu).Contains (output c.cpu).base :=
    ⟨by omega, by change (output c.cpu).base.toNat < (output c.cpu).base.toNat + 96; omega⟩
  have read : (Access.read (s.reg 18#5) .byte).permitted s.mem = true := by
    rw [cursor.output]
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.canRead _ (c.readOutput _ first)
  have write : (Access.write (s.reg 18#5) .byte).permitted s.mem = true := by
    rw [cursor.output]
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.canWrite _ (c.writeOutput _ first)
  simp (config := {decide := true}) [emit, insn, execute, DataGrants, Op.step, Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, reg_put, reg_advance,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, BitVec.add_zero, word, read, write]

theorem emit_native {base : Addr} (c : Invocation base) {s : CPU} (cursor : Cursor base c.cpu s 100)
    (ctx : Context c s) : Replay riscvInstructions base s (observations emit s) (emitted s) :=
  fragment_replay wrapper_segments.2.2.2.1 cursor.pc (ctx.loaded .wrapper) (ctx.code_grant .wrapper) (emit_grants c cursor ctx)

end Crypto.BlsG2Compress.RISCV64
