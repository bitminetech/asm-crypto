import Proofs.AES128CTR.RISCV64CtrCopySetup

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ChaCha20 (XorWrites atByte atByte_add singleWordWrites singleByteWrites xorWord xorByte)
open Crypto.ChaCha20.ARM64 (CopyWidth)
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 8192

def ctrCopyCount (s : CPU) : Nat := (s.reg 6#5).toNat

def ctrCopyGuardOffset : CopyWidth → Nat
  | .word => 0x18a
  | .byte => 0x1aa

def ctrCopyBodyOffset : CopyWidth → Nat
  | .word => 0x190
  | .byte => 0x1ae

def ctrCopyLatchOffset : CopyWidth → Nat
  | .word => 0x1a8
  | .byte => 0x1c6

def ctrCopyExitOffset : CopyWidth → Nat
  | .word => 0x1aa
  | .byte => 0xba

def ctrCopyStep (w : CopyWidth) (s : CPU) : CPU := (copyRepeat w).step (runCopy w (runCopyGuard w s))

def ctrCopyKeeps (r : Reg) : Prop := r = 2#5 ∨ r = 9#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5

structure CtrCopyResult (base : BitVec 64) (w : CopyWidth) (n : Nat) (s out : CPU) : Prop where
  writes : XorWrites (copySource s) (copyStream s) (copyTarget s) n s.mem out.mem
  source : copySource out = atByte (copySource s) n
  target : copyTarget out = atByte (copyTarget s) n
  stream : copyStream out = atByte (copyStream s) n
  count : ctrCopyCount out = ctrCopyCount s - n
  registers : ∀ r, ctrCopyKeeps r → out.reg r = s.reg r
  pc : out.pc = ctrXorPC base (ctrCopyGuardOffset w)

private theorem ctr_pc_back (base : BitVec 64) (offset delta : Nat) (inside : delta ≤ offset) :
    ctrXorPC base offset + (-BitVec.ofNat 64 delta) = ctrXorPC base (offset - delta) := by
  have advance := ctr_pc_plus base (offset - delta) delta
  rw [Nat.sub_add_cancel inside] at advance
  rw [← BitVec.sub_eq_add_neg, ← advance, BitVec.add_sub_cancel]

theorem ctr_copy_guard_effect (base : BitVec 64) (w : CopyWidth) (s : CPU) (pc : s.pc = ctrXorPC base (ctrCopyGuardOffset w)) :
    let out := runCopyGuard w s
    out.pc = ctrXorPC base (if ctrCopyCount s < w.bytes then ctrCopyExitOffset w else ctrCopyBodyOffset w) ∧
    out.mem = s.mem ∧ (∀ r : Reg, r ≠ 5#5 → out.reg r = s.reg r) := by
  obtain ⟨cursor, mem, regs⟩ := copy_guard_effect w s
  refine ⟨?_, mem, regs⟩
  rw [cursor, pc]
  by_cases short : (s.reg 6#5).toNat < w.bytes
  · have h : ctrCopyCount s < w.bytes := short
    rw [if_pos short, if_pos h]
    cases w with
    | word => exact ctr_pc_plus base 0x18a 32
    | byte => exact ctr_pc_back base 0x1aa 240 (by decide)
  · have h : ¬ ctrCopyCount s < w.bytes := short
    rw [if_neg short, if_neg h]
    cases w with
    | word => exact ctr_pc_plus base 0x18a 6
    | byte => exact ctr_pc_plus base 0x1aa 4

private theorem copy_ref_memory (w : CopyWidth) (s : CPU) :
    XorWrites (copySource s) (copyStream s) (copyTarget s) w.bytes s.mem (copyMemory w s) := by
  cases w with
  | word => exact singleWordWrites _ _ _ _
  | byte =>
    have value (a b : BitVec 8) : (a.zeroExtend 64 ^^^ b.zeroExtend 64).setWidth 8 = a ^^^ b := by
      simp [BitVec.zeroExtend, BitVec.setWidth_xor, BitVec.setWidth_setWidth_of_le]
    have write : copyMemory .byte s = xorByte s.mem (copySource s) (copyStream s) (copyTarget s) := by
      change s.mem.write8 (copyTarget s) ((((s.mem.read8 (copySource s)).zeroExtend 64) ^^^
        ((s.mem.read8 (copyStream s)).zeroExtend 64)).setWidth 8) = _
      rw [value]
      rfl
    rw [write]
    exact singleByteWrites _ _ _ _

private theorem copy_repeat_effect (base : BitVec 64) (w : CopyWidth) (s : CPU)
    (pc : s.pc = ctrXorPC base (ctrCopyLatchOffset w)) :
    (copyRepeat w).step s = {s with pc := ctrXorPC base (ctrCopyGuardOffset w)} := by
  cases w with
  | word =>
    change {s with pc := s.pc + (-30#64)} = _
    rw [show s.pc = ctrXorPC base 0x1a8 from pc, ctr_pc_back base 0x1a8 30 (by decide)]
    rfl
  | byte =>
    change {s with pc := s.pc + (-28#64)} = _
    rw [show s.pc = ctrXorPC base 0x1c6 from pc, ctr_pc_back base 0x1c6 28 (by decide)]
    rfl

attribute [local irreducible] runCopy runCopyGuard

set_option maxHeartbeats 800000 in
theorem ctr_copy_step_effect (base : BitVec 64) (w : CopyWidth) (s : CPU)
    (pc : s.pc = ctrXorPC base (ctrCopyGuardOffset w)) (admitWidth : w.bytes ≤ ctrCopyCount s) :
    CtrCopyResult base w w.bytes s (ctrCopyStep w s) := by
  let ready := runCopyGuard w s
  let copied := runCopy w ready
  obtain ⟨guard, prevMem, prevReg⟩ := ctr_copy_guard_effect base w s pc
  have entered : ready.pc = ctrXorPC base (ctrCopyBodyOffset w) := by rw [show ready.pc = _ from guard, if_neg (Nat.not_lt_of_le admitWidth)]
  obtain ⟨mem, cursor, src, dst, key, count, reg20, reg2, reg9, reg21, reg22, reg23⟩ := copy_effect w ready
  have atRepeat : copied.pc = ctrXorPC base (ctrCopyLatchOffset w) := by
    rw [show copied.pc = _ from cursor, entered]
    cases w with
    | word => exact ctr_pc_plus base 0x190 24
    | byte => exact ctr_pc_plus base 0x1ae 24
  have source : copySource ready = copySource s := prevReg 18#5 (by decide)
  have target : copyTarget ready = copyTarget s := prevReg 19#5 (by decide)
  have stream : copyStream ready = copyStream s := prevReg 7#5 (by decide)
  have oldCount : ready.reg 6#5 = s.reg 6#5 := prevReg 6#5 (by decide)
  have copiedMemory := copy_ref_memory w ready
  rw [source, stream, target, show ready.mem = s.mem from prevMem, ← mem] at copiedMemory
  have unchanged (r : Reg) (h : ctrCopyKeeps r) : copied.reg r = s.reg r := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact reg2.trans (prevReg _ (by decide))
    · exact reg9.trans (prevReg _ (by decide))
    · exact reg20.trans (prevReg _ (by decide))
    · exact reg21.trans (prevReg _ (by decide))
    · exact reg22.trans (prevReg _ (by decide))
    · exact reg23.trans (prevReg _ (by decide))
  have bound : w.bytes < 2 ^ 64 := by cases w <;> decide
  have sufficient : BitVec.ofNat 64 w.bytes ≤ s.reg 6#5 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact admitWidth
  have shape : ctrCopyStep w s = {copied with pc := ctrXorPC base (ctrCopyGuardOffset w)} := copy_repeat_effect base w copied atRepeat
  rw [shape]
  refine ⟨copiedMemory, src.trans (congrArg (fun p => atByte p w.bytes) source),
    dst.trans (congrArg (fun p => atByte p w.bytes) target), key.trans (congrArg (fun p => atByte p w.bytes) stream),
    ?_, unchanged, rfl⟩
  change (copied.reg 6#5).toNat = _
  rw [show copied.reg 6#5 = _ from count, oldCount, BitVec.toNat_sub_of_le sufficient, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound]
  rfl

def ctrCopyLoop (w : CopyWidth) : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s => ctrCopyLoop w n (ctrCopyStep w s)

structure CopySeparation (s : CPU) (size : Nat) : Prop where
  source : ∀ i < size, ∀ j < size, atByte (copySource s) i ≠ atByte (copyTarget s) j
  stream : ∀ i < size, ∀ j < size, atByte (copyStream s) i ≠ atByte (copyTarget s) j

private theorem outside_copy (p dest : BitVec 64) (width : Nat) (disjoint : ∀ j < width, p ≠ atByte dest j) :
    width ≤ (p - dest).toNat := by
  by_contra! close
  exact disjoint _ close (address_reconstruct dest p).symm

attribute [local irreducible] ctrCopyStep

set_option maxRecDepth 8192 in
theorem ctr_copy_loop_effect (base : BitVec 64) (w : CopyWidth) (n : Nat) (s : CPU)
    (pc : s.pc = ctrXorPC base (ctrCopyGuardOffset w)) (enough : w.bytes * n ≤ ctrCopyCount s)
    (apart : CopySeparation s (w.bytes * n)) :
    CtrCopyResult base w (w.bytes * n) s (ctrCopyLoop w n s) := by
  induction n generalizing s with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, pc⟩ <;>
      simp [ctrCopyLoop, XorWrites, atByte]
  | succ n ih =>
    let next := ctrCopyStep w s
    have room : w.bytes ≤ ctrCopyCount s := by rw [Nat.mul_succ] at enough; omega
    have head := ctr_copy_step_effect base w s pc room
    have tailRoom : w.bytes * n ≤ ctrCopyCount next := by
      rw [head.count]
      rw [Nat.mul_succ] at enough
      omega
    have separate : CopySeparation next (w.bytes * n) := by
      constructor
      · intro i hi j hj
        rw [head.source, head.target, atByte_add, atByte_add]
        apply apart.source <;> rw [Nat.mul_succ] <;> omega
      · intro i hi j hj
        rw [head.stream, head.target, atByte_add, atByte_add]
        apply apart.stream <;> rw [Nat.mul_succ] <;> omega
    have tail := ih next head.pc tailRoom separate
    have later := tail.writes
    rw [head.source, head.stream, head.target] at later
    have total : w.bytes + w.bytes * n = w.bytes * (n + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    have fits : w.bytes + w.bytes * n ≤ 2 ^ 64 := by
      have limit : ctrCopyCount s < 2 ^ 64 := (s.reg 6#5).isLt
      omega
    have writes := head.writes.append later fits
      (fun i hi => outside_copy _ _ _ (fun j hj => apart.source _ (by omega) _ (by omega)))
      (fun i hi => outside_copy _ _ _ (fun j hj => apart.stream _ (by omega) _ (by omega)))
    rw [total] at writes
    change CtrCopyResult base w (w.bytes * (n + 1)) s (ctrCopyLoop w n next)
    refine ⟨writes, ?_, ?_, ?_, ?_, fun r keep => (tail.registers r keep).trans (head.registers r keep), tail.pc⟩
    · rw [tail.source, head.source, atByte_add, total]
    · rw [tail.target, head.target, atByte_add, total]
    · rw [tail.stream, head.stream, atByte_add, total]
    · rw [tail.count, head.count, Nat.sub_sub, total]

def ctrCopyWords (s : CPU) : CPU := ctrCopyLoop .word (ctrCopyCount s / 8) s
def ctrCopyTail (s : CPU) : CPU := runCopyGuard .word (ctrCopyWords s)
def ctrCopyBytes (s : CPU) : CPU := ctrCopyLoop .byte (ctrCopyCount s % 8) (ctrCopyTail s)
def ctrCopyChunk (s : CPU) : CPU := runCopyGuard .byte (ctrCopyBytes s)

structure CtrChunkResult (base : BitVec 64) (s out : CPU) : Prop where
  writes : XorWrites (copySource s) (copyStream s) (copyTarget s) (ctrCopyCount s) s.mem out.mem
  source : copySource out = atByte (copySource s) (ctrCopyCount s)
  target : copyTarget out = atByte (copyTarget s) (ctrCopyCount s)
  registers : ∀ r, ctrCopyKeeps r → out.reg r = s.reg r
  pc : out.pc = ctrXorPC base 0xba

private theorem copy_keeps_not_scratch (r : Reg) (keeps : ctrCopyKeeps r) : r ≠ 5#5 := by
  rcases keeps with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
theorem ctr_copy_chunk_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x18a)
    (apart : CopySeparation s (ctrCopyCount s)) : CtrChunkResult base s (ctrCopyChunk s) := by
  let words := ctrCopyWords s
  let tail := ctrCopyTail s
  let bytes := ctrCopyBytes s
  let out := ctrCopyChunk s
  let count := ctrCopyCount s
  let full := 8 * (count / 8)
  let rest := count % 8
  have sum : full + rest = count := by dsimp [full, rest]; omega
  have within : full ≤ count := by omega
  have wordApart : CopySeparation s full :=
    ⟨fun i hi j hj => apart.source i (by omega) j (by omega), fun i hi j hj => apart.stream i (by omega) j (by omega)⟩
  have head : CtrCopyResult base .word full s words := ctr_copy_loop_effect base .word (count / 8) s pc within wordApart
  have remainder : ctrCopyCount words = rest := by rw [head.count]; omega
  obtain ⟨tailPC, mem, regs⟩ := ctr_copy_guard_effect base .word words head.pc
  have small : ctrCopyCount words < CopyWidth.word.bytes := by
    rw [remainder]
    exact Nat.mod_lt _ (by decide : 0 < 8)
  have beginTail : tail.pc = ctrXorPC base 0x1aa := by rw [show tail.pc = _ from tailPC, if_pos small]; rfl
  have tailMem : tail.mem = words.mem := mem
  have source : copySource tail = atByte (copySource s) full := (regs 18#5 (by decide)).trans head.source
  have stream : copyStream tail = atByte (copyStream s) full := (regs 7#5 (by decide)).trans head.stream
  have target : copyTarget tail = atByte (copyTarget s) full := (regs 19#5 (by decide)).trans head.target
  have tailCount : ctrCopyCount tail = rest := by
    unfold ctrCopyCount
    rw [show tail.reg 6#5 = words.reg 6#5 from regs 6#5 (by decide)]
    exact remainder
  have tailApart : CopySeparation tail rest := by
    constructor
    · intro i hi j hj
      rw [source, target, atByte_add, atByte_add]
      exact apart.source _ (by omega) _ (by omega)
    · intro i hi j hj
      rw [stream, target, atByte_add, atByte_add]
      exact apart.stream _ (by omega) _ (by omega)
  have finish : CtrCopyResult base .byte rest tail bytes := by
    have enough : CopyWidth.byte.bytes * rest ≤ ctrCopyCount tail := by
      simp [CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, tailCount]
    have separate : CopySeparation tail (CopyWidth.byte.bytes * rest) := by
      simpa [CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes] using tailApart
    simpa only [CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, Nat.one_mul] using
      (ctr_copy_loop_effect base .byte rest tail beginTail enough separate)
  have empty : ctrCopyCount bytes < CopyWidth.byte.bytes := by
    rw [finish.count, tailCount, Nat.sub_self]
    decide
  obtain ⟨cursor, endMem, endRegs⟩ := ctr_copy_guard_effect base .byte bytes finish.pc
  have afterMem : out.mem = bytes.mem := endMem
  have latest := finish.writes
  rw [source, stream, target, tailMem] at latest
  have fits : full + rest ≤ 2 ^ 64 := by
    rw [sum]
    exact Nat.le_of_lt (s.reg 6#5).isLt
  have writes := head.writes.append latest fits
    (fun i hi => outside_copy _ _ _ (fun j hj => apart.source _ (by omega) _ (by omega)))
    (fun i hi => outside_copy _ _ _ (fun j hj => apart.stream _ (by omega) _ (by omega)))
  rw [sum] at writes
  change CtrChunkResult base s out
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [afterMem]
    exact writes
  · change out.reg 18#5 = _
    rw [show out.reg 18#5 = bytes.reg 18#5 from endRegs 18#5 (by decide)]
    change copySource bytes = _
    rw [finish.source, source, atByte_add, sum]
  · change out.reg 19#5 = _
    rw [show out.reg 19#5 = bytes.reg 19#5 from endRegs 19#5 (by decide)]
    change copyTarget bytes = _
    rw [finish.target, target, atByte_add, sum]
  · intro r keep
    have clean := copy_keeps_not_scratch r keep
    exact (endRegs r clean).trans ((finish.registers r keep).trans ((regs r clean).trans (head.registers r keep)))
  · rw [show out.pc = _ from cursor, if_pos empty]
    rfl

end Crypto.AES128CTR.RISCV64
