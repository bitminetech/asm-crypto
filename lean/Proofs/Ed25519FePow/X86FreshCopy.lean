import Proofs.Ed25519FePow.X86FreshControl
import Proofs.X25519Mul.X86StackProduct

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ARM64.Imported (write64_cells_outside bv_add_sub_add_left)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X25519.Add.X86_64 (memoryWords)

def transferWordFrom (srcReg : GPR) (src dst : Val) (dstReg : GPR) (loadLen storeLen : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some srcReg, disp := src}), loadLen⟩,
   ⟨.mov .q (.mem {base := some dstReg, disp := dst}) (.reg .rax), storeLen⟩]

theorem transferWordFrom_effect (s : Cpu) (srcReg : GPR) (src dst : Val) (dstReg : GPR) (loadLen storeLen : Nat)
    (other : dstReg ≠ .rax) (live : s.ms = none) :
    let t := execute (transferWordFrom srcReg src dst dstReg loadLen storeLen) s
    t = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get srcReg + src)),
      mem := s.mem.writeSize .q (s.regs.get dstReg + dst) (s.mem.readSize .q (s.regs.get srcReg + src)),
      rip := s.rip + BitVec.ofNat 64 loadLen + BitVec.ofNat 64 storeLen} := by
  let read : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some srcReg, disp := src}), loadLen⟩
  let write : Instr := ⟨.mov .q (.mem {base := some dstReg, disp := dst}) (.reg .rax), storeLen⟩
  have load :
      step read s = {s with
        regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get srcReg + src)),
        rip := s.rip + BitVec.ofNat 64 loadLen} := by
    dsimp only [read]
    rw [ step_mov_reg_mem _ _ _ live rfl]
    simp [Value.writeView_q, Ea.addr, Ea.offset]
  have liveLoad : (step read s).ms = none := (congrArg Cpu.ms load).trans live
  change step write (step read s) = _
  dsimp only [write]
  rw [ step_mov_mem_reg _ _ _ liveLoad rfl, load]
  simp [Cpu.getReg, Value.trunc_q, Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne, Ne.symm other]

abbrev transferWord (src dst : Val) (dstReg : GPR) (storeLen : Nat) :=
  transferWordFrom .rsp src dst dstReg 5 storeLen

theorem transferWord_effect (s : Cpu) (src dst : Val) (dstReg : GPR) (storeLen : Nat)
    (other : dstReg ≠ .rax) (live : s.ms = none) :
    let t := execute (transferWord src dst dstReg storeLen) s
    t = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + src)),
      mem := s.mem.writeSize .q (s.regs.get dstReg + dst) (s.mem.readSize .q (s.regs.get .rsp + src)),
      rip := s.rip + 5#64 + BitVec.ofNat 64 storeLen} :=
  transferWordFrom_effect s .rsp src dst dstReg 5 storeLen other live

private theorem source_word_preserved (m : Mem) (sp v : Val) (i j : Fin 4) :
    (m.writeSize .q (sp + BitVec.ofNat 64 (32 + 8 * i.val)) v).readSize .q
      (sp + BitVec.ofNat 64 (64 + 8 * j.val)) =
    m.readSize .q (sp + BitVec.ofNat 64 (64 + 8 * j.val)) := by
  rw [byteView_read64, byteView_read64, byteView_write64]
  apply read64_eq_of_cells
  intro k
  apply write64_cells_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left]
  have low : 32 + 8 * i.val < 2 ^ 64 := by have := i.isLt; omega
  have high : 64 + 8 * j.val + k.val < 2 ^ 64 := by have := j.isLt; have := k.isLt; omega
  have ordered : BitVec.ofNat 64 (32 + 8 * i.val) ≤ BitVec.ofNat 64 (64 + 8 * j.val + k.val) := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt high]
    have := i.isLt
    omega
  rw [BitVec.toNat_sub_of_le ordered, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt high]
  have := i.isLt
  omega

def squareCopy (s : Cpu) := execute powerSquareCopy s

set_option maxHeartbeats 3500000 in
theorem squareCopy_effect (s : Cpu) (live : s.ms = none) :
    let t := squareCopy s
    t.mem = Crypto.X25519.Mul.X86_64.writes s.mem (s.regs.get .rsp + 32#64)
      (Crypto.X25519.Mul.X86_64.nthWord (memoryWords s (s.regs.get .rsp + 64#64))) 4 ∧
    t.regs = s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + 88#64)) ∧
    t.rip = s.rip + 40#64 ∧ t.ms = none := by
  let p := s.regs.get .rsp
  let word (offset : Nat) := s.mem.readSize .q (p + BitVec.ofNat 64 offset)
  let m1 := s.mem.writeSize .q (p + 32#64) (word 64)
  let m2 := m1.writeSize .q (p + 40#64) (word 72)
  let m3 := m2.writeSize .q (p + 48#64) (word 80)
  let a := execute (transferWord 64#64 32#64 .rsp 5) s
  let b := execute (transferWord 72#64 40#64 .rsp 5) a
  let c := execute (transferWord 80#64 48#64 .rsp 5) b
  have aEq : a = {s with regs := s.regs.set .rax (word 64), mem := m1, rip := s.rip + 10#64} := by
    simpa [BitVec.add_assoc] using transferWord_effect s 64#64 32#64 .rsp 5 (by decide) live
  have aLive : a.ms = none := (congrArg Cpu.ms aEq).trans live
  have bEq : b = {s with regs := s.regs.set .rax (word 72), mem := m2, rip := s.rip + 20#64} := by
    have effect := transferWord_effect a 72#64 40#64 .rsp 5 (by decide) aLive
    change b = _ at effect
    rw [aEq, Regs.get_set_ne _ _ _ _ (by decide), Regs.set_set_same,
      show m1.readSize .q (p + 72#64) = word 72 from source_word_preserved s.mem p (word 64) 0 1] at effect
    simpa [p, BitVec.add_assoc] using effect
  have bLive : b.ms = none := (congrArg Cpu.ms bEq).trans live
  have cEq : c = {s with regs := s.regs.set .rax (word 80), mem := m3, rip := s.rip + 30#64} := by
    have effect := transferWord_effect b 80#64 48#64 .rsp 5 (by decide) bLive
    change c = _ at effect
    have value : m2.readSize .q (p + 80#64) = word 80 :=
      (source_word_preserved m1 p (word 72) 1 2).trans (source_word_preserved s.mem p (word 64) 0 2)
    rw [bEq, Regs.get_set_ne _ _ _ _ (by decide), Regs.set_set_same, value] at effect
    simpa [p, BitVec.add_assoc] using effect
  have cLive : c.ms = none := (congrArg Cpu.ms cEq).trans live
  have effect := transferWord_effect c 88#64 56#64 .rsp 5 (by decide) cLive
  change execute (transferWord 88#64 56#64 .rsp 5) c = _ at effect
  have value : m3.readSize .q (p + 88#64) = word 88 :=
    (source_word_preserved m2 p (word 80) 2 3).trans
      ((source_word_preserved m1 p (word 72) 1 3).trans (source_word_preserved s.mem p (word 64) 0 3))
  rw [cEq, Regs.get_set_ne _ _ _ _ (by decide), Regs.set_set_same, value] at effect
  change (execute (transferWord 88#64 56#64 .rsp 5) c).mem = _ ∧
    (execute (transferWord 88#64 56#64 .rsp 5) c).regs = _ ∧
    (execute (transferWord 88#64 56#64 .rsp 5) c).rip = _ ∧
    (execute (transferWord 88#64 56#64 .rsp 5) c).ms = none
  rw [cEq, effect]
  simp [Crypto.X25519.Mul.X86_64.writes, Crypto.X25519.Mul.X86_64.nthWord, memoryWords, m3, m2, m1, word, p, BitVec.add_assoc, live]

end Crypto.Ed25519.FePow.X86_64
