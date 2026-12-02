import Proofs.AES128CTR.X86Code
import Proofs.AES128CTR.Sbox
import Proofs.Poly1305.X86Init
import X86.Theorems

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (step_mov)

private def scratchOperand (i : Nat) : Operand := .mem (fromReg .rsp (BitVec.ofNat 64 (8 * i)))

private def scratchLoad (r : GPR) (i : Nat) : Instr :=
  ⟨.mov .q (.reg r) (scratchOperand i), if i = 0 then 4 else 5⟩

private def scratchXor (r : GPR) (i : Nat) : Instr :=
  ⟨.bin .xor .q (.reg r) (scratchOperand i), if i = 0 then 4 else 5⟩

def squareInputs (s : Cpu) : Planes 64 := fun i =>
  s.readMem .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))

private def resultReg (i : Fin 8) : GPR := (#v[GPR.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]).get i

def squareOutputs (s : Cpu) : Planes 64 := fun i => s.regs.get (resultReg i)

def squareCode : List Instr :=
  [scratchLoad .r8 0, scratchXor .r8 4, scratchXor .r8 6,
   scratchLoad .r9 4, scratchXor .r9 6, scratchXor .r9 7,
   scratchLoad .r10 1, scratchXor .r10 5,
   scratchLoad .r11 4, scratchXor .r11 5, scratchXor .r11 6, scratchXor .r11 7,
   scratchLoad .r12 2, scratchXor .r12 4, scratchXor .r12 7,
   scratchLoad .r13 5, scratchXor .r13 6,
   scratchLoad .r14 3, scratchXor .r14 5,
   scratchLoad .r15 6, scratchXor .r15 7]

def squareStarts : Vector Nat 7 := #v[29, 130, 159, 252, 281, 310, 339]
def squareOffsets : Vector Nat 7 := #v[0x7d, 0x259, 0x2e8, 0x487, 0x516, 0x5a5, 0x634]

set_option maxRecDepth 4096 in
theorem square_bound (site : Fin 7) :
    let start := squareStarts.get site
    byteLength (sboxInstructions.take start) = squareOffsets.get site ∧
      ((sboxInstructions.drop start).take squareCode.length).mapM decodeChunk = some squareCode := by
  fin_cases site <;> decide +kernel

private theorem xor_step (s : Cpu) (dst : GPR) (src : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : (Op.bin .xor .q (.reg dst) src).lockIllegal = false) :
    step ⟨.bin .xor .q (.reg dst) src, len⟩ s =
      let next := s.rip + BitVec.ofNat 64 len
      let value := s.regs.get dst ^^^ s.readOperand .q next src
      let (af, after) := s.undefBit
      ((after.setFlags (Flags.logic .q value af s.flags)).setReg .q dst value).setRip next := by
  have form : wellFormed2 (.reg dst) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, form, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem square_effect (s : Cpu) (live : s.ms = none) :
    let out := execute squareCode s
    squareOutputs out = square (squareInputs s) ∧ squareInputs out = squareInputs s ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.rip = s.rip + 104#64 := by
  constructor
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [squareCode, execute, scratchLoad, scratchXor, scratchOperand,
        squareOutputs, squareInputs, square, resultReg, Vector.get, step_mov, xor_step, live, wellFormed2, Op.lockIllegal,
        Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.undefBit, Cpu.readMem, fromReg, Ea.addr, Ea.offset, Value.writeView,
        Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [squareCode, execute, scratchLoad, scratchXor, scratchOperand,
      step_mov, xor_step, live, wellFormed2, Op.lockIllegal, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Cpu.readMem, fromReg, Ea.addr, Ea.offset, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
      BitVec.add_assoc]
    funext i
    simp (config := {decide := true}) [squareInputs, Cpu.readMem, Regs.get_set_ne]

def affineLaneCode (i : Fin 8) : List Instr :=
  let xor (j : Fin 8) : Instr := ⟨.bin .xor .q (.reg .rax) (.reg (resultReg (i + j))), 3⟩
  let dest : Operand := .mem (fromReg .rdi (BitVec.ofNat 64 (8 * i.val)))
  [⟨.mov .q (.reg .rax) (.reg (resultReg i)), 3⟩, xor 4, xor 5, xor 6, xor 7] ++
    (if (0x63#8).getLsbD i.val then [⟨.un .not .q (.reg .rax), 3⟩] else []) ++
    [⟨.mov .q dest (.reg .rax), if i = 0 then 3 else 4⟩]

private def affineLanes : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem affine_bound :
    let code := affineLanes.flatMap affineLaneCode
    byteLength (sboxInstructions.take 472) = 0x83c ∧
      ((sboxInstructions.drop 472).take code.length).mapM decodeChunk = some code := by
  decide +kernel

private theorem truncate_word (value : Val) : Value.trunc .q value = value := by
  change value &&& BitVec.allOnes 64 = value
  exact BitVec.and_allOnes

private theorem read_word_register (s : Cpu) (r : GPR) : s.getReg .q r = s.regs.get r :=
  truncate_word _

private theorem not_step (s : Cpu) (live : s.ms = none) :
    step ⟨.un .not .q (.reg .rax), 3⟩ s = (s.setReg .q .rax (~~~s.regs.get .rax)).setRip (s.rip + 3#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, read_word_register]

def runAffineLane (s : Cpu) (i : Fin 8) : Cpu := execute (affineLaneCode i) s

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
theorem affine_lane_effect (s : Cpu) (live : s.ms = none) (i : Fin 8) :
    let out := runAffineLane s i
    out.mem = s.mem.writeSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) (affine (squareOutputs s) i) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ squareOutputs out = squareOutputs s ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;>
      simp (config := {decide := true}) [runAffineLane, affineLaneCode, execute, squareOutputs,
        resultReg, Vector.get, affine, step_mov, xor_step, not_step, live, wellFormed2, Op.lockIllegal,
        Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.undefBit, fromReg, Ea.addr, Ea.offset, Value.writeView, read_word_register, Regs.get_set_same, Regs.get_set_ne]
  · fin_cases i <;>
      simp (config := {decide := true}) [runAffineLane, affineLaneCode, execute, resultReg, Vector.get,
        step_mov, xor_step, not_step, live, wellFormed2, Op.lockIllegal, Operand.isMem, Cpu.readOperand,
        Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.writeView,
        Regs.get_set_same, Regs.get_set_ne]
  · constructor
    · funext p
      fin_cases i <;> fin_cases p <;>
        simp (config := {decide := true}) [runAffineLane, affineLaneCode, execute, squareOutputs, resultReg, Vector.get,
          step_mov, xor_step, not_step, live, wellFormed2, Op.lockIllegal, Operand.isMem, Cpu.readOperand,
          Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.writeView,
          Regs.get_set_same, Regs.get_set_ne]
    · fin_cases i <;>
        simp (config := {decide := true}) [runAffineLane, affineLaneCode, execute, resultReg, Vector.get,
          step_mov, xor_step, not_step, live, wellFormed2, Op.lockIllegal, Operand.isMem, Cpu.readOperand,
          Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.writeView,
          Regs.get_set_same, Regs.get_set_ne]

def writeAffineLanes (mem : Mem) (base : BitVec 64) (data : Planes 64) (lanes : List (Fin 8)) : Mem :=
  lanes.foldl (fun m i => m.writeSize .q (base + BitVec.ofNat 64 (8 * i.val)) (affine data i)) mem

theorem affine_fold_effect (s : Cpu) (live : s.ms = none) (lanes : List (Fin 8)) :
    let out := lanes.foldl runAffineLane s
    out.mem = writeAffineLanes s.mem (s.regs.get .rdi) (squareOutputs s) lanes ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ squareOutputs out = squareOutputs s ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  induction lanes generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, live⟩
  | cons i lanes ih =>
    obtain ⟨mem, ptr, value, sp, running⟩ := affine_lane_effect s live i
    obtain ⟨afterMem, afterPtr, afterValue, afterSP, afterLive⟩ := ih (runAffineLane s i) running
    refine ⟨?_, afterPtr.trans ptr, afterValue.trans value, afterSP.trans sp, afterLive⟩
    unfold writeAffineLanes at afterMem ⊢
    rw [List.foldl_cons, afterMem, mem, ptr, value]
    rfl

theorem affine_effect (s : Cpu) (live : s.ms = none) :
    let out := affineLanes.foldl runAffineLane s
    out.mem = writeAffineLanes s.mem (s.regs.get .rdi) (squareOutputs s) affineLanes ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ squareOutputs out = squareOutputs s ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := affine_fold_effect s live affineLanes

private def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
private def xorRegister (dst src : GPR) : Instr := ⟨.bin .xor .q (.reg dst) (.reg src), 3⟩

def timesXCode : List Instr :=
  [move .rdx .r15, move .r15 .r14, move .r14 .r13, move .r13 .r12,
   move .r12 .r11, xorRegister .r12 .rdx, move .r11 .r10, xorRegister .r11 .rdx,
   move .r10 .r9, move .r9 .r8, xorRegister .r9 .rdx, move .r8 .rdx]

def coefficientAddress (s : Cpu) (offset : Nat) : BitVec 64 :=
  s.regs.get .rsp + s.regs.get .rcx * 8#64 + BitVec.ofNat 64 offset

private def loadCoefficient (offset : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, index := some .rcx, scale := .s8, disp := BitVec.ofNat 64 offset}),
    if offset < 128 then 5 else 8⟩

def multiplyBody (offset : Nat) : List Instr := timesXCode ++ [loadCoefficient offset] ++
  affineLanes.flatMap (fun i => [move .rdx .rax,
    ⟨.bin .and .q (.reg .rdx) (scratchOperand i.val), if i = 0 then 4 else 5⟩,
    xorRegister (resultReg i) .rdx])

def loopDisplacement (offset : Nat) : BitVec 64 := if offset < 128 then -137#64 else -140#64

def multiplyBranch (offset : Nat) : List Instr :=
  [⟨.un .dec .q (.reg .rcx), 3⟩, ⟨.jcc .ns (loopDisplacement offset), 6⟩]

private def multiplyStarts : Vector Nat 4 := #v[75, 205, 377, 433]
private def multiplyOffsets : Vector Nat 4 := #v[0x169, 0x3d4, 0x6e0, 0x7b0]
def multiplyDisplacements : Vector Nat 4 := #v[64, 192, 256, 128]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem multiply_bound (site : Fin 4) :
    let start := multiplyStarts.get site
    let displacement := multiplyDisplacements.get site
    let code := multiplyBody displacement ++ multiplyBranch displacement
    byteLength (sboxInstructions.take start) = multiplyOffsets.get site ∧
      ((sboxInstructions.drop start).take code.length).mapM decodeChunk = some code := by
  fin_cases site <;> decide +kernel

private theorem and_step (s : Cpu) (src : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : (Op.bin .and .q (.reg .rdx) src).lockIllegal = false) :
    step ⟨.bin .and .q (.reg .rdx) src, len⟩ s =
      let next := s.rip + BitVec.ofNat 64 len
      let value := s.regs.get .rdx &&& s.readOperand .q next src
      let (af, after) := s.undefBit
      ((after.setFlags (Flags.logic .q value af s.flags)).setReg .q .rdx value).setRip next := by
  have form : wellFormed2 (.reg .rdx) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, form, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, read_word_register]

def runMultiplyBody (s : Cpu) (offset : Nat) : Cpu := execute (multiplyBody offset) s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem multiply_body_effect (s : Cpu) (live : s.ms = none) (offset : Nat) :
    let out := runMultiplyBody s offset
    squareOutputs out = multiplyStep (squareInputs s) (s.readMem .q (coefficientAddress s offset)) (squareOutputs s) ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rcx = s.regs.get .rcx ∧
      out.rip = s.rip + (if offset < 128 then 128#64 else 131#64) := by
  constructor
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [runMultiplyBody, multiplyBody, timesXCode, move, xorRegister, resultReg,
        loadCoefficient, affineLanes, coefficientAddress, scratchOperand, Vector.get, squareOutputs, squareInputs,
        multiplyStep, timesX, execute, step_mov, xor_step, and_step, live, wellFormed2, Op.lockIllegal,
        Operand.isMem, Cpu.readOperand, Cpu.writeOperand, read_word_register, Cpu.readMem, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset, Scale.toVal, fromReg, Value.writeView,
        Regs.get_set_same, Regs.get_set_ne] <;> ac_rfl
  · by_cases short : offset < 128 <;>
      simp (config := {decide := true}) [runMultiplyBody, multiplyBody, timesXCode, move, xorRegister, resultReg,
        loadCoefficient, affineLanes, scratchOperand, Vector.get, execute, step_mov, xor_step, and_step, live,
        wellFormed2, Op.lockIllegal, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, read_word_register, Cpu.setReg,
        Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.writeView, Regs.get_set_same, Regs.get_set_ne, short, BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem multiply_branch_effect (s : Cpu) (offset : Nat) (i : Fin 8) (live : s.ms = none)
    (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (address : canonical (s.rip + 9#64 + loopDisplacement offset) = true) :
    let out := execute (multiplyBranch offset) s
    out.regs = s.regs.set .rcx (s.regs.get .rcx - 1#64) ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = (if i = 0 then s.rip + 9#64 else s.rip + 9#64 + loopDisplacement offset) := by
  let reduced : Cpu := { s with
    regs := s.regs.set .rcx (s.regs.get .rcx - 1#64)
    flags := Flags.dec .q (s.regs.get .rcx) s.flags
    rip := s.rip + 3#64 }
  have decrement : step ⟨.un .dec .q (.reg .rcx), 3⟩ s = reduced := by
    rw [step_dec_reg .q .rcx live]
    simp [reduced, read_word_register, Flags.subResult, Value.writeView]
  have checked : Cc.ns.eval reduced.flags = true →
      canonical (reduced.rip + BitVec.ofNat 64 6 + loopDisplacement offset) = true := by
    intro _
    simpa [reduced, BitVec.add_assoc] using address
  have flag : Cc.ns.eval reduced.flags = (i != 0) := by
    change Cc.ns.eval (Flags.dec .q (s.regs.get .rcx) s.flags) = _
    rw [index]
    fin_cases i <;> rfl
  unfold multiplyBranch execute
  simp only [List.foldl_cons, List.foldl_nil, decrement]
  rw [step_jcc .ns _ (by exact live) checked, flag]
  by_cases last : i = 0 <;> simp [last, reduced, live, BitVec.add_assoc]

def runMultiplyStep (s : Cpu) (offset : Nat) : Cpu := execute (multiplyBranch offset) (runMultiplyBody s offset)

set_option maxRecDepth 4096 in
theorem multiply_step_effect (s : Cpu) (offset : Nat) (i : Fin 8) (live : s.ms = none)
    (index : s.regs.get .rcx = BitVec.ofNat 64 i.val) (address : canonical s.rip = true) :
    let out := runMultiplyStep s offset
    squareOutputs out = multiplyStep (squareInputs s) (s.readMem .q (coefficientAddress s offset)) (squareOutputs s) ∧
      squareInputs out = squareInputs s ∧ out.regs.get .rcx = s.regs.get .rcx - 1#64 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rdi ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = (if i = 0 then s.rip + (if offset < 128 then 137#64 else 140#64) else s.rip) := by
  let body := runMultiplyBody s offset
  obtain ⟨value, mem, bodyLive, sp, rdi, count, pc⟩ := multiply_body_effect s live offset
  have destination : body.rip + 9#64 + loopDisplacement offset = s.rip := by
    rw [pc]
    by_cases short : offset < 128 <;> simp [short, loopDisplacement, BitVec.add_assoc]
  have target : canonical (body.rip + 9#64 + loopDisplacement offset) = true := by rwa [destination]
  obtain ⟨regs, stayed, running, branch⟩ := multiply_branch_effect body offset i bodyLive (count.trans index) target
  have retained : (runMultiplyStep s offset).regs.get .rsp = s.regs.get .rsp := by
    change (execute (multiplyBranch offset) body).regs.get .rsp = _
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide), sp]
  have pointer : (runMultiplyStep s offset).regs.get .rdi = s.regs.get .rdi := by
    change (execute (multiplyBranch offset) body).regs.get .rdi = _
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide), rdi]
  refine ⟨?_, ?_, ?_, retained, pointer, stayed.trans mem, running, ?_⟩
  · change squareOutputs (execute (multiplyBranch offset) body) = _
    rw [← value]
    funext p
    change (execute (multiplyBranch offset) body).regs.get (resultReg p) = body.regs.get (resultReg p)
    rw [regs]
    fin_cases p <;> simp (config := {decide := true}) [resultReg, Vector.get]
  · funext p
    change (runMultiplyStep s offset).mem.readSize .q
      ((runMultiplyStep s offset).regs.get .rsp + BitVec.ofNat 64 (8 * p.val)) =
        s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * p.val))
    have memory : (runMultiplyStep s offset).mem = s.mem := stayed.trans mem
    rw [memory, retained]
  · change (execute (multiplyBranch offset) body).regs.get .rcx = _
    rw [regs, Regs.get_set_same, count]
  · change (execute (multiplyBranch offset) body).rip = _
    rw [branch]
    by_cases last : i = 0
    · rw [if_pos last, if_pos last, pc]
      by_cases short : offset < 128 <;> simp [short, BitVec.add_assoc]
    · rw [if_neg last, if_neg last, destination]

private def descending : Nat → List Nat
  | 0 => []
  | n + 1 => n :: descending n

def runMultiplication (s : Cpu) (offset count : Nat) : Cpu :=
  (descending count).foldl (fun state _ => runMultiplyStep state offset) s

private def coefficientSlot (s : Cpu) (offset i : Nat) : BitVec 64 :=
  s.regs.get .rsp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 offset

attribute [local irreducible] runMultiplyStep

set_option maxRecDepth 4096 in
theorem multiplication_loop_effect (s : Cpu) (offset count : Nat) (bound : count ≤ 8)
    (index : 0 < count → s.regs.get .rcx = BitVec.ofNat 64 (count - 1))
    (live : s.ms = none) (address : 0 < count → canonical s.rip = true) :
    let out := runMultiplication s offset count
    squareOutputs out = (descending count).foldl
      (fun plans i => multiplyStep (squareInputs s) (s.readMem .q (coefficientSlot s offset i)) plans) (squareOutputs s) ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.ms = none ∧
      out.rip = (if count = 0 then s.rip else s.rip + (if offset < 128 then 137#64 else 140#64)) := by
  induction count generalizing s with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, live, rfl⟩
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let next := runMultiplyStep s offset
    have start : s.regs.get .rcx = BitVec.ofNat 64 i.val := index (Nat.zero_lt_succ n)
    obtain ⟨result, input, count, sp, rdi, mem, running, pc⟩ :=
      multiply_step_effect s offset i live start (address (Nat.zero_lt_succ n))
    have notLast (positive : 0 < n) : i ≠ 0 := fun eq => (Nat.ne_of_gt positive) (congrArg Fin.val eq)
    have decrement : ∀ j : Fin 8, j.val ≠ 0 →
        BitVec.ofNat 64 j.val - 1#64 = BitVec.ofNat 64 (j.val - 1) := by
      decide +kernel
    have index' (positive : 0 < n) : next.regs.get .rcx = BitVec.ofNat 64 (n - 1) := by
      change next.regs.get .rcx = _ at count
      rw [count, start]
      exact decrement i (Nat.ne_of_gt positive)
    have address' (positive : 0 < n) : canonical next.rip = true := by
      change next.rip = _ at pc
      rw [pc, if_neg (notLast positive)]
      exact address (Nat.zero_lt_succ n)
    obtain ⟨after, afterInput, afterMem, afterSP, afterRDI, afterLive, afterPC⟩ :=
      ih next (by omega) index' running address'
    have coeff (j : Nat) : coefficientSlot next offset j = coefficientSlot s offset j := by
      change next.regs.get .rsp = _ at sp
      rw [coefficientSlot, coefficientSlot, sp]
    have here : coefficientAddress s offset = coefficientSlot s offset n := by
      rw [coefficientAddress, coefficientSlot, start]
      simp [i, ← BitVec.ofNat_mul, Nat.mul_comm]
    simp only [runMultiplication, descending, List.foldl_cons]
    refine ⟨?_, afterInput.trans input, afterMem.trans mem, afterSP.trans sp, afterRDI.trans rdi, afterLive, ?_⟩
    · change squareOutputs (runMultiplication next offset n) = _
      rw [after, input, result, here]
      change next.mem = s.mem at mem
      simp only [Cpu.readMem, coeff, mem]
    · change (runMultiplication next offset n).rip = _
      rw [afterPC, pc]
      by_cases zero : n = 0
      · subst n
        rfl
      · simp [zero, notLast (Nat.pos_of_ne_zero zero)]

theorem multiplication_effect (s : Cpu) (offset : Nat) (index : s.regs.get .rcx = 7#64)
    (initial : squareOutputs s = fun _ => 0) (live : s.ms = none) (address : canonical s.rip = true) :
    let out := runMultiplication s offset 8
    squareOutputs out = multiply (squareInputs s) (fun i => s.readMem .q (coefficientSlot s offset i.val)) ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.ms = none ∧
      out.rip = s.rip + (if offset < 128 then 137#64 else 140#64) := by
  obtain ⟨result, rest⟩ := multiplication_loop_effect s offset 8 (by decide) (fun _ => index) live (fun _ => address)
  refine ⟨?_, rest⟩
  rw [result, initial]
  rfl

end Crypto.AES128CTR.X86_64
