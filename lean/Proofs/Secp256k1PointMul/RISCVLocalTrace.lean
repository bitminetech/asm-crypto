import Proofs.Secp256k1PointMul.RISCVSelectRound

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations execute)
open Crypto.RISCV64.Linked (Replay)

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

theorem inspect_public {s t : CPU} (pc : s.pc = t.pc)
    (scalarPtr : s.reg 18#5 = t.reg 18#5) (counter : s.reg 19#5 = t.reg 19#5) :
    observations inspect s = observations inspect t := by
  have scalarBits : s.regs[18] = t.regs[18] := scalarPtr
  have counterBits : s.regs[19] = t.regs[19] := counter
  simp (config := {decide := true}) [inspect_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, pc, scalarBits, counterBits]

theorem mask_public {s t : CPU} (pc : s.pc = t.pc) : observations mask s = observations mask t := by
  simp (config := {decide := true}) [mask_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, pc]

theorem select_public {s t : CPU} (pc : s.pc = t.pc)
    (stack : s.reg 2#5 = t.reg 2#5) (cursor : s.reg 6#5 = t.reg 6#5) :
    observations select s = observations select t := by
  have stackBits : s.regs[2] = t.regs[2] := stack
  have cursorBits : s.regs[6] = t.regs[6] := cursor
  simp (config := {decide := true}) [select_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, pc, stackBits, cursorBits]

theorem latch_public {s t : CPU} (pc : s.pc = t.pc) : observations latch s = observations latch t := by
  simp [latch_exact, observations, Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, pc]

theorem select_trace_public {base : Addr} {s t : CPU} {b c : Bool} (a : Work base s) (d : Work base t)
    (pcS : s.pc = base + 198#64) (pcT : t.pc = base + 198#64)
    (stack : s.reg 2#5 = t.reg 2#5) (startS : s.reg 6#5 = 0#64) (startT : t.reg 6#5 = 0#64)
    (maskS : s.reg 5#5 = if b then -1#64 else 0#64) (maskT : t.reg 5#5 = if c then -1#64 else 0#64)
    (n : Nat) (fits : n ≤ 12) : selectTrace s n = selectTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have limit : n ≤ 12 := by omega
    have hs := (select_prefix s b a pcS startS maskS n limit).2
    have ht := (select_prefix t c d pcT startT maskT n limit).2
    have pc : (selectPrefix s n).pc = (selectPrefix t n).pc := by rw [hs.pc, ht.pc, pcS, pcT]
    have sp := hs.frame.stack.trans (stack.trans ht.frame.stack.symm)
    change selectTrace s n ++ observations select (selectPrefix s n) =
      selectTrace t n ++ observations select (selectPrefix t n)
    rw [ih limit, select_public pc sp (hs.cursor.trans ht.cursor.symm)]


private theorem before_selector {base : Addr} {s : CPU} (w : Work base s) (c : WithScalar s)
    (i : Fin 256) (pc : s.pc = base + 174#64) (counter : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    let bit := !(scalarValue s).testBit i.val
    (examined s).pc = base + 190#64 ∧ (masked s).pc = base + 198#64 ∧
    Work base (masked s) ∧ (masked s).reg 6#5 = 0#64 ∧
    ((masked s).reg 5#5 = if bit then -1#64 else 0#64) ∧ (masked s).reg 2#5 = s.reg 2#5 := by
  have a : Inspected s (examined s) i := inspect_effect s i counter
  have b : Masked (examined s) (masked s) := mask_effect _
  have start := inspect_replay w pc i counter (c.read_word i)
  have ePC : (examined s).pc = base + 190#64 := by rw [a.pc, pc, BitVec.add_assoc]; rfl
  have eWork := w.after_replay start a.frame.stack (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) a.memory)
  have second := mask_replay eWork ePC
  have mPC : (masked s).pc = base + 198#64 := by rw [b.pc, ePC, BitVec.add_assoc]; rfl
  have work := eWork.after_replay second b.frame.stack
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) b.memory)
  refine ⟨ePC, mPC, work, b.cursor, ?_, b.frame.stack.trans a.frame.stack⟩
  rw [b.value, a.bit]
  rfl

theorem selection_trace_public {base : Addr} {s t : CPU} (a : Work base s) (b : Work base t)
    (ascalar : WithScalar s) (bscalar : WithScalar t) (i : Fin 256)
    (aPC : s.pc = base + 174#64) (bPC : t.pc = base + 174#64)
    (aIndex : s.reg 19#5 = BitVec.ofNat 64 i.val) (bIndex : t.reg 19#5 = BitVec.ofNat 64 i.val)
    (sameSP : s.reg 2#5 = t.reg 2#5) (sameScalar : s.reg 18#5 = t.reg 18#5) :
    selectRoundEvents s = selectRoundEvents t := by
  obtain ⟨ea, ma, wa, za, ba, sa⟩ := before_selector a ascalar i aPC aIndex
  obtain ⟨eb, mb, wb, zb, bb, sb⟩ := before_selector b bscalar i bPC bIndex
  have stack := sa.trans (sameSP.trans sb.symm)
  have first := inspect_public (aPC.trans bPC.symm) sameScalar (aIndex.trans bIndex.symm)
  have second := mask_public (ea.trans eb.symm)
  have third := select_trace_public wa wb ma mb stack za zb ba bb 12 (by decide)
  have outA := (select_prefix (masked s) _ wa ma za ba 12 (by decide)).2
  have outB := (select_prefix (masked t) _ wb mb zb bb 12 (by decide)).2
  have pcA : (chosen s).pc = base + 236#64 := by
    change (selectPrefix (masked s) 12).pc = _
    rw [outA.pc, ma, BitVec.add_assoc]
    rfl
  have pcB : (chosen t).pc = base + 236#64 := by
    change (selectPrefix (masked t) 12).pc = _
    rw [outB.pc, mb, BitVec.add_assoc]
    rfl
  rw [selectRoundEvents, selectRoundEvents, first, second, third, latch_public (pcA.trans pcB.symm)]

end Crypto.Secp256k1.PointMul.RISCV64
