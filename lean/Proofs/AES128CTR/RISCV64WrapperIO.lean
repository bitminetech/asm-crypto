import Proofs.AES128CTR.RISCV64WrapperExpand

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20 (atByte)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def wrapperHeaderCode : List Op :=
  [scalar (.addi 5 0 24) 2, scalar (.store .double 5 20 8) 4, scalar (.store .double 21 20 16) 4]

def wrapperXorArguments : List Op :=
  [scalar (.add 10 0 2) 2, scalar (.add 11 0 18) 2, scalar (.load .double 12 19 8) 4, scalar (.add 12 12 19) 2,
    scalar (.addi 13 20 24) 4, scalar (.add 14 0 21) 2, scalar (.addi 15 0 0) 2]

def wrapperXorCall : Op := aesCall 0x694#64
def wrapperSuccessStatus : Op := scalar (.addi 10 0 0) 2

def wrapperHeaderBase (s : CPU) : BitVec 64 := s.reg 13#5 + 8#64
def wrapperSource (s : CPU) : BitVec 64 := s.mem.read64 (s.reg 12#5 + 8#64) + s.reg 12#5
def wrapperTarget (s : CPU) : BitVec 64 := s.reg 13#5 + 24#64

def writeWrapperHeader (s : CPU) (m : Crypto.RISCV64.Memory) : Crypto.RISCV64.Memory :=
  writeWords m (wrapperHeaderBase s) (fun i => if i = 0 then 24#64 else wrapperInputCount s) 2

def wrapperSetupCall (s : CPU) : CPU := wrapperXorCall.step (runDecoded wrapperXorArguments (runDecoded wrapperHeaderCode s))
def wrapperReady (s : CPU) : CPU := wrapperSetupCall (wrapperExpanded s)

theorem wrapper_io_code_bound :
    ((ctrInstructions.drop 28).take 12).mapM decodeChunk =
      some (wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall, wrapperSuccessStatus]) := by
  decide +kernel

structure OutsideWrapperIO (s : CPU) (p : BitVec 64) : Prop where
  schedule : 704 ≤ (p - wrapperStack s).toNat
  work : 672 ≤ (p - (wrapperStack s - 672#64)).toNat
  header : 16 ≤ (p - wrapperHeaderBase s).toNat

structure WrapperIOAccess (s : CPU) : Prop where
  expand : WrapperExpandAccess s
  offset : ∀ j : Fin 8, let p := s.reg 12#5 + 8#64 + BitVec.ofNat 64 j.val
    OutsideWrapperIO s p ∧ 104 ≤ (p - savedBase s).toNat
  scheduleOutsideHeader : ∀ (i : Fin 11) (j : Fin 8) (k : Fin 8), 16 ≤
    (mixLaneAddress (wrapperScheduleSlot s i) j + BitVec.ofNat 64 k.val - wrapperHeaderBase s).toNat

structure WrapperReadyEffect (base : BitVec 64) (s expanded out : CPU) (key : AES128Key) : Prop where
  schedulePtr : out.reg 10#5 = wrapperStack s
  counter : out.reg 11#5 = s.reg 11#5
  source : out.reg 12#5 = wrapperSource s
  target : out.reg 13#5 = wrapperTarget s
  count : out.reg 14#5 = wrapperInputCount s
  mode : out.reg 15#5 = 0#64
  stack : out.reg 2#5 = wrapperStack s
  link : out.reg 1#5 = wrapperPC base 0x80
  schedule : ∀ i : Fin 11, readPlanesAt out (wrapperScheduleSlot s i) = schedulePlanes key i
  memory : out.mem = writeWrapperHeader s expanded.mem
  frame : ∀ p, OutsideWrapperIO s p → out.mem.cells p = (wrapperSavedMemory s).cells p
  pc : out.pc = ctrXorPC base 0

abbrev WrapperReadyResult (base : BitVec 64) (s out : CPU) (key : AES128Key) : Prop :=
  WrapperReadyEffect base s (wrapperExpanded s) out key

set_option maxRecDepth 8192 in
private theorem wrapper_header_effect (s : CPU) :
    runDecoded wrapperHeaderCode s =
      ((s.advance 10).put 5#5 24#64).write
        ((s.mem.write64 (s.reg 20#5 + 8#64) 24#64).write64 (s.reg 20#5 + 16#64) (s.reg 21#5)) := by
  simp (config := {decide := true}) [wrapperHeaderCode, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.Width.store]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from rfl]

set_option maxRecDepth 8192 in
private theorem wrapper_xor_arguments_effect (s : CPU) :
    runDecoded wrapperXorArguments s = ((((((s.advance 18).put 10#5 (s.reg 2#5)).put 11#5 (s.reg 18#5)).put 12#5
      (s.mem.read64 (s.reg 19#5 + 8#64) + s.reg 19#5)).put 13#5 (s.reg 20#5 + 24#64)).put 14#5 (s.reg 21#5)).put 15#5 0#64 := by
  simp (config := {decide := true}) [wrapperXorArguments, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.Width.load]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc, show s.reg 0#5 = 0#64 from rfl]

theorem wrapper_status_effect (s : CPU) : wrapperSuccessStatus.step s = (s.advance 2).put 10#5 0#64 := by
  change (s.advance 2).put 10#5 (s.reg 0#5 + 0#64) = _
  rw [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add]

attribute [local irreducible] runDecoded wrapperExpanded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wrapper_ready_from_expanded (base : BitVec 64) (s expanded : CPU) (key : AES128Key)
    (checked : WrapperExpandedResult base s expanded key) (access : WrapperIOAccess s) :
    WrapperReadyEffect base s expanded (wrapperSetupCall expanded) key := by
  let headers := runDecoded wrapperHeaderCode expanded
  let prepared := runDecoded wrapperXorArguments headers
  let out := wrapperSetupCall expanded
  have headerShape : headers = _ := wrapper_header_effect expanded
  have headerReg (r : Reg) (keep : r ≠ 5#5) : headers.reg r = expanded.reg r := by
    rw [headerShape, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, if_neg keep, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  have headerMemory : headers.mem = writeWrapperHeader s expanded.mem := by
    rw [headerShape, Crypto.RISCV64.memory_write, checked.target, checked.count]
    simp (config := {decide := true}) only [writeWrapperHeader, writeWords, wrapperHeaderBase,
      Nat.mul_zero, Nat.mul_one, BitVec.add_zero, if_true, if_false, BitVec.add_assoc]
    rfl
  have offset : headers.mem.read64 (s.reg 12#5 + 8#64) = s.mem.read64 (s.reg 12#5 + 8#64) := by
    apply read64_eq_of_cells
    intro j
    obtain ⟨apart, noSaves⟩ := access.offset j
    rw [headerMemory, writeWrapperHeader, writeWords_outside _ _ _ _ _ apart.header]
    exact (checked.frame _ apart.schedule apart.work).trans (writeWords_outside _ _ _ _ _ noSaves)
  have shape : prepared = _ := wrapper_xor_arguments_effect headers
  have atCall : prepared.pc = wrapperPC base 0x7c := by
    have headerPC : headers.pc = wrapperPC base 0x6a := by
      rw [headerShape, Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, checked.pc, wrapper_pc_plus]
    rw [shape]
    simp only [Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, headerPC, wrapper_pc_plus]
  have final : out = {prepared.put 1#5 (wrapperPC base 0x80) with pc := ctrXorPC base 0} := by
    change wrapperXorCall.step prepared = _
    rw [wrapperXorCall, aes_call_effect, atCall, wrapper_pc_plus base 0x7c 4, wrapper_pc_plus base 0x7c 0x694]
    rfl
  have mem : out.mem = writeWrapperHeader s expanded.mem := by
    rw [final]
    change (prepared.put 1#5 (wrapperPC base 0x80)).mem = _
    rw [Crypto.RISCV64.memory_put, shape]
    simpa only [Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance] using headerMemory
  have reg (r : Reg) : out.reg r = (prepared.put 1#5 (wrapperPC base 0x80)).reg r := by
    rw [final]
    rfl
  change WrapperReadyEffect base s expanded out key
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mem, ?_, congrArg CPU.pc final⟩
  · rw [reg, shape]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
    exact (headerReg 2#5 (by decide)).trans checked.stack
  · rw [reg, shape]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
    exact (headerReg 18#5 (by decide)).trans checked.counter
  · rw [reg, shape]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
    rw [headerReg 19#5 (by decide), checked.input, offset]
    rfl
  · rw [reg, shape]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
    rw [headerReg 20#5 (by decide), checked.target]
    rfl
  · rw [reg, shape]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
    exact (headerReg 21#5 (by decide)).trans checked.count
  · rw [reg, shape]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
  · rw [reg, shape]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false]
    exact (headerReg 2#5 (by decide)).trans checked.stack
  · rw [reg]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
  · intro i
    rw [← checked.schedule i]
    funext j
    unfold readPlanesAt
    rw [mem]
    exact read64_eq_of_cells _ (fun k => writeWords_outside _ _ _ _ _ (access.scheduleOutsideHeader i j k))
  · intro p apart
    rw [mem, writeWrapperHeader, writeWords_outside _ _ _ _ _ apart.header]
    exact checked.frame p apart.schedule apart.work

set_option maxRecDepth 8192 in
theorem wrapper_ready_effect (base : BitVec 64) (s : CPU) (key : AES128Key)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) (access : WrapperIOAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec) :
    WrapperReadyResult base s (wrapperReady s) key :=
  wrapper_ready_from_expanded base s (wrapperExpanded s) key (wrapper_expand_effect base s key pc aligned room access.expand encoded) access

end Crypto.AES128CTR.RISCV64
