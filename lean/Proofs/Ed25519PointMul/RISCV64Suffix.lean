import Proofs.Ed25519PointMul.RISCV64SelectReplay

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp observePolyCode_length)
open Crypto.Poly1305.RISCV64 (Op execute)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

abbrev Tracked (r : Reg) : Prop := r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 3#5 ∨ r = 4#5
abbrev Unchanged (r : Reg) : Prop := r = 8#5 ∨ r = 9#5 ∨ r = 3#5 ∨ r = 4#5

private theorem maskKeeps (s : CPU) (r : Reg) (which : Tracked r) :
    (maskRun s).reg r = s.reg r := by
  rcases which with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [maskRun, maskCode, NativeOp.step, Crypto.X25519.Invert.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.advance, CPU.put, CPU.reg]

private theorem pcReg (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl

private theorem latchKeeps (s : CPU) (r : Reg) (which : Unchanged r) :
    (afterScalarLatch s).reg r = s.reg r := by
  let mid := (s.advance 2).put 18#5 (s.reg 18#5 + (-1#64))
  change ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-78#64)).step mid).reg r = s.reg r
  have regs : mid.reg r = s.reg r := by
    rcases which with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) [mid]
  change (if 0 ≤ (mid.reg 18#5).toInt then {mid with pc := mid.pc + (-78#64)} else mid.advance 4).reg r = s.reg r
  by_cases h : 0 ≤ (mid.reg 18#5).toInt
  · exact (congrArg (fun x : CPU => x.reg r) (if_pos h)).trans ((pcReg mid _ r).trans regs)
  · rw [if_neg h, Crypto.RISCV64.reg_advance]; exact regs

theorem tracked_select (s : CPU) (r : Reg) (which : Tracked r) :
    (selectLoop s 16).reg r = s.reg r := by
  apply selectLoop_keeps
  all_goals rcases which with rfl | rfl | rfl | rfl | rfl <;> decide

theorem tracked_of_unchanged {r : Reg} (h : Unchanged r) : Tracked r := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

def masked (s : CPU) := maskRun s
def selected (s : CPU) := selectLoop (masked s) 16
def suffix (s : CPU) := afterScalarLatch (selected s)
def suffixEvents (s : CPU) := maskEvents s ++ (selectEvents (masked s) 16 ++ latchEvents (selected s))

theorem suffixEvents_length (s : CPU) : (suffixEvents s).length = 139 := by
  rw [suffixEvents, List.length_append, List.length_append, selectEvents_length, maskEvents,
    List.length_append, List.length_append, observePolyCode_length, observePolyCode_length]
  rfl

structure SuffixResult {base : Addr} (c : Call base) (s t : CPU) (i : Fin 256) : Prop where
  pc : t.pc = if 0 < i.val then base + 172#64 else base + 254#64
  stack : t.reg 2#5 = (frameRegion c.cpu).base
  counter : t.reg 18#5 = BitVec.ofNat 64 i.val - 1#64
  keeps : ∀ r, Unchanged r → t.reg r = s.reg r
  bytes : pointAt t (accumulatorRegion c.cpu).base =
    if ScalarBit (scalarAt s (scalarRegion c.cpu).base) i.val then pointAt s (accumulatorRegion c.cpu).base
      else pointAt s (doubledRegion c.cpu).base
  frame : ∀ p, ¬(accumulatorRegion c.cpu).Contains p → t.mem.cells p = s.mem.cells p

theorem suffixReplay {base : Addr} (c : Call base) {s : CPU} {past : List (List Access)}
    (prefixRun : Trace base c.cpu c.start past s) (i : Fin 256)
    (pc : s.pc = base + 190#64) (sp : s.reg 2#5 = (frameRegion c.cpu).base)
    (idx : s.reg 18#5 = BitVec.ofNat 64 i.val)
    (scalar : s.reg 9#5 = (scalarRegion c.cpu).base) :
    Trace base c.cpu s (suffixEvents s) (suffix s) ∧ SuffixResult c s (suffix s) i := by
  have head := maskReplay c prefixRun pc i idx scalar
  have m := pointMask_effect s
  have mpc : (masked s).pc = base + 218#64 := by rw [show (masked s).pc = _ from m.pc, pc, BitVec.add_assoc]; rfl
  have cursor : (masked s).reg 7#5 = (frameRegion c.cpu).base := m.start.trans sp
  have limit : (masked s).reg 13#5 = (masked s).reg 7#5 + 128#64 := m.limit.trans (congrArg (· + 128#64) m.start.symm)
  let choose := !scalarBit s
  have mask : (masked s).reg 5#5 = if choose then -1#64 else 0#64 := by
    unfold masked
    unfold choose
    rw [m.mask]
    cases scalarBit s <;> rfl
  have noWrap : ((masked s).reg 7#5).toNat + 128 < 2^64 := cursor.symm ▸ c.slotNoWrap
  have middle := selectReplay c (prefixRun.append head) mpc cursor limit choose mask 16 (by decide)
  have k := selectLoop_effect (masked s) choose mask limit noWrap 16 (by decide)
  have atLatch : (selected s).pc = base + 248#64 := by
    rw [show (selected s).pc = _ from k.pc, if_neg (by decide), mpc, BitVec.add_assoc]
    rfl
  have after := latchReplay c ((prefixRun.append head).append middle) atLatch
  have sc := latch_effect (selected s) i
    ((tracked_select (masked s) 18#5 (.inr (.inr (.inl rfl)))).trans (m.index.trans idx))
  have accum : (masked s).reg 7#5 = (accumulatorRegion c.cpu).base := cursor
  have twice : (masked s).reg 7#5 + 128#64 = (doubledRegion c.cpu).base := by
    rw [accum]
    unfold accumulatorRegion doubledRegion slice
    rw [BitVec.add_assoc]
    rfl
  refine ⟨head.append (middle.append after), ⟨?_, sc.2.2.2.trans (k.stack.trans (m.stack.trans sp)),
    sc.2.1, ?_, ?_, ?_⟩⟩
  · rw [show (suffix s).pc = _ from sc.1, atLatch]
    split <;> simp [BitVec.add_assoc]
  · intro r which
    exact (latchKeeps _ r which).trans
      ((tracked_select (masked s) r (tracked_of_unchanged which)).trans (maskKeeps _ r (tracked_of_unchanged which)))
  · have copied := selectBytes (masked s) choose mask limit noWrap
    rw [twice, accum] at copied
    have first : pointAt (suffix s) (accumulatorRegion c.cpu).base =
        pointAt (selected s) (accumulatorRegion c.cpu).base := by
      unfold pointAt
      rw [show (suffix s).mem = _ from sc.2.2.1]
    rw [first, show pointAt (selected s) (accumulatorRegion c.cpu).base = _ from copied, ← scalar, ← scalarBit_eq s i idx]
    unfold pointAt
    rw [show (masked s).mem = _ from m.memory]
    unfold choose
    cases scalarBit s <;> rfl
  · intro p away
    have valid : (accumulatorRegion c.cpu).Valid := slice_valid c.stack.ram.noWrap (by change 880 ≤ 1248; decide) (by decide)
    rw [show (suffix s).mem = _ from sc.2.2.1, show (selected s).mem = _ from k.memory, accum]
    rw [writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid _ away)]
    rw [show (masked s).mem = _ from m.memory]

end Crypto.Ed25519.PointMul.RISCV64
