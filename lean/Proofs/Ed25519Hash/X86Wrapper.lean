import Proofs.Ed25519Hash.X86Decode
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.Hash.X86_64

open X86
open Crypto.SHA512Block.X86_64 (seedDecode)

def wrapperEnter : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 312#64), 7⟩]

def wrapperHeader : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 208#64}) (.imm 88#64), 12⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 216#64}) (.imm 24#64), 12⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 224#64}) (.reg .rdx), 8⟩,
   ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩]

def copyLoad : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rcx}), 4⟩

def copyStore : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, disp := 232#64}) (.reg .rax), 8⟩

def copyAdvance : Instr := ⟨.bin .add .d (.reg .rcx) (.imm 8#64), 3⟩
def copyCompare : Instr := ⟨.bin .cmp .d (.reg .rcx) (.reg .rdx), 2⟩
def copyBranch : Instr := ⟨.jcc .b (-19#64), 2⟩
def copyBody : List Instr := [copyLoad, copyStore, copyAdvance, copyCompare, copyBranch]

def initArgs : List Instr := [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩]

def prefixArgs : List Instr :=
  initArgs ++ [⟨.lea .q .rsi {base := some .rsp, disp := 208#64}, 8⟩]

def messageArgs : List Instr :=
  initArgs ++ [⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩]

def finalArgs : List Instr :=
  initArgs ++ [⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩]

def wrapperReturn : List Instr :=
  [⟨.bin .add .q (.reg .rsp) (.imm 312#64), 7⟩, ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

theorem wrapper_decodes (profile : LinkProfile) :
    ((image profile).toList.take 3).mapM seedDecode = some wrapperEnter ∧
    (((image profile).toList.drop 3).take 7).mapM seedDecode = some wrapperHeader ∧
    (((image profile).toList.drop 10).take 5).mapM seedDecode = some copyBody ∧
    (((image profile).toList.drop 15).take 1).mapM seedDecode = some initArgs ∧
    (((image profile).toList.drop 17).take 2).mapM seedDecode = some prefixArgs ∧
    (((image profile).toList.drop 20).take 2).mapM seedDecode = some messageArgs ∧
    (((image profile).toList.drop 23).take 2).mapM seedDecode = some finalArgs ∧
    ((image profile).toList.drop 26).mapM seedDecode = some wrapperReturn := by
  cases profile <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem header_effect (s : Cpu) (live : s.ms = none) :
    let out := run wrapperHeader s
    out.rip = s.rip + 43#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rcx = 0#64 ∧
      out.regs.get .rbx = s.regs.get .rcx ∧ out.regs.get .rbp = s.regs.get .rdx ∧
      out.regs.get .rdx = s.mem.readSize .q (s.regs.get .rsi) ∧
      out.mem = ((s.mem.writeSize .q (s.regs.get .rsp + 208#64) 88#64).writeSize .q
        (s.regs.get .rsp + 216#64) 24#64).writeSize .q
        (s.regs.get .rsp + 224#64) (s.mem.readSize .q (s.regs.get .rsi)) := by
  simp (config := {decide := true}) [wrapperHeader, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc,
    Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Cpu.setFlags]

def copiedWordMemory (s : Cpu) : Mem :=
  s.mem.writeSize .q (s.regs.get .rsp + s.regs.get .rcx + 232#64)
    (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rcx))

private theorem trunc_toNat (a : Val) : (Value.trunc .d a).toNat = a.toNat % (2^32) := by
  change (a &&& 0xffffffff#64).toNat = _
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

private theorem trunc_add (a : Val) :
    Value.trunc .d (Value.trunc .d a + Value.trunc .d 8#64) = Value.trunc .d (a + 8#64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [trunc_toNat, BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
  omega

private theorem trunc_twice (a : Val) :
    Value.trunc .d (Value.trunc .d a) = Value.trunc .d a := by
  exact BitVec.eq_of_toNat_eq (by rw [trunc_toNat, trunc_toNat, Nat.mod_mod])

set_option maxHeartbeats 2000000 in
theorem word_stored (s : Cpu) (live : s.ms = none) :
    let out := run [copyLoad, copyStore, copyAdvance, copyCompare] s
    out.mem = copiedWordMemory s ∧ out.rip = s.rip + 17#64 ∧ out.ms = none ∧
      out.regs.get .rcx = Value.trunc .d (s.regs.get .rcx + 8#64) ∧
      out.regs.get .rdx = s.regs.get .rdx ∧ out.regs.get .rdi = s.regs.get .rdi ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      out.regs.get .rbx = s.regs.get .rbx ∧
      out.flags.cf = (Value.trunc .d (s.regs.get .rcx + 8#64)).ult (Value.trunc .d (s.regs.get .rdx)) := by
  simp (config := {decide := true}) [copyLoad, copyStore, copyAdvance, copyCompare, copiedWordMemory,
    step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
    Cpu.getReg, Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, Flags.addResult, Flags.sub, Scale.toVal, trunc_add, Flags.subCF, Value.uval, trunc_twice, BitVec.ult]

structure WordResult (s out : Cpu) (index length : Nat) : Prop where
  mem : out.mem = copiedWordMemory s
  pc : out.rip = if index + 8 < length then s.rip else s.rip + 19#64
  live : out.ms = none
  indexReg : out.regs.get .rcx = BitVec.ofNat 64 (index + 8)
  lengthReg : out.regs.get .rdx = s.regs.get .rdx
  prefixReg : out.regs.get .rdi = s.regs.get .rdi
  stackReg : out.regs.get .rsp = s.regs.get .rsp
  messageReg : out.regs.get .rbp = s.regs.get .rbp
  outputReg : out.regs.get .rbx = s.regs.get .rbx

theorem copyBranch_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 - 19#64) = true) :
    step copyBranch s = {s with rip := if s.flags.cf then s.rip + 2#64 - 19#64 else s.rip + 2#64} := by
  cases cf : s.flags.cf <;>
    simp_all [copyBranch, step, Cpu.stopped, Cc.eval, Cpu.setRipChecked, Cpu.setRip, BitVec.sub_eq_add_neg]

private theorem trunc_small (n : Nat) (fit : n < 2^32) :
    Value.trunc .d (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  change BitVec.ofNat 64 n &&& 0xffffffff#64 = _
  have h : (BitVec.ofNat 64 n).toNat < 2^32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact fit
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2^32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem copyWord_effect (s : Cpu) (index length : Nat) (live : s.ms = none)
    (indexReg : s.regs.get .rcx = BitVec.ofNat 64 index)
    (lengthReg : s.regs.get .rdx = BitVec.ofNat 64 length)
    (indexFit : index + 8 < 2^32) (lengthFit : length < 2^32)
    (target : canonical s.rip = true) :
    WordResult s (run copyBody s) index length := by
  let before := run [copyLoad, copyStore, copyAdvance, copyCompare] s
  obtain ⟨mem, pc, running, cursor, count, source, stack, message, output, cf⟩ := word_stored s live
  have jump : before.rip + 2#64 - 19#64 = s.rip := by
    change before.rip = _ at pc
    rw [pc]
    bv_omega
  have increment : Value.trunc .d (s.regs.get .rcx + 8#64) = BitVec.ofNat 64 (index + 8) := by
    rw [indexReg, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add,
      trunc_small _ indexFit]
  have comparison : before.flags.cf = decide (index + 8 < length) := by
    change before.flags.cf = _ at cf
    rw [cf, increment, lengthReg, trunc_small _ lengthFit]
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show index + 8 < 2^64 by omega), Nat.mod_eq_of_lt (show length < 2^64 by omega)]
  change WordResult s (step copyBranch before) index length
  rw [copyBranch_effect before running (jump ▸ target)]
  refine ⟨mem, ?_, running, cursor.trans increment, count, source, stack, message, output⟩
  change (if before.flags.cf then before.rip + 2#64 - 19#64 else before.rip + 2#64) = _
  rw [comparison, jump, pc, BitVec.add_assoc]
  by_cases more : index + 8 < length <;> simp [more]

end Crypto.Ed25519.Hash.X86_64
