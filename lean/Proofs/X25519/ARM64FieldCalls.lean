import Proofs.X25519.ARM64Calls
import Proofs.X25519.ARM64FieldImage
import Proofs.Ed25519Add.ARM64Replay
import Proofs.Ed25519Sub.ARM64Replay
import Proofs.X25519MulA24.ARM64Replay

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.X25519.Add (FieldElement Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.Ed25519.Add.ARM64 (Operands)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)


def WorkImage (job : Work) : BitVec 64 → Arm64.Program :=
  match job with
  | .add .. => Crypto.Ed25519.Add.ARM64.image
  | .sub .. => Crypto.Ed25519.Sub.ARM64.image
  | .mul .. => Crypto.X25519.Mul.Standard.ARM64.image
  | .scale .. => Crypto.X25519.MulA24.ARM64.image

def WorkCode : Work → List Arm64.Instr
  | .add .. => Crypto.Ed25519.Add.ARM64.program
  | .sub .. => Crypto.Ed25519.Sub.ARM64.program
  | .mul .. => Crypto.X25519.Mul.Standard.ARM64.program
  | .scale .. => Crypto.X25519.MulA24.ARM64.program

structure StackSlots (s : Arm64.State) : Prop where
  reads : ∀ (slot : Slot) (i : Fin 4),
    s.mem.canRead (s.sp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 (i.val * 8)) 8 = true
  writes : ∀ (slot : Slot) (i : Fin 4),
    s.mem.canWrite (s.sp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 (i.val * 8)) 8 = true

private theorem Slot.operands {before called : Arm64.State} {dest left right : Slot}
    (slots : StackSlots before) (memory : called.mem = before.mem)
    (arg0 : called.readReg64 .x0 = before.sp + BitVec.ofNat 64 left.offset)
    (arg1 : called.readReg64 .x1 = before.sp + BitVec.ofNat 64 right.offset)
    (arg2 : called.readReg64 .x2 = before.sp + BitVec.ofNat 64 dest.offset) :
    Operands called := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [memory, arg0]
    exact slots.reads left i
  · intro i
    rw [memory, arg1]
    exact slots.reads right i
  · intro i
    rw [memory, arg2]
    exact slots.writes dest i

structure WorkEffect (job : Work) (before called out : Arm64.State) : Prop where
  pc : out.pc = called.readReg64 .lr
  sp : out.sp = before.sp
  live : out.status = called.status
  readable : ∀ p n, before.mem.canRead p n = true → out.mem.canRead p n = true
  cells : ∀ p, 32 ≤ (p - (before.sp + BitVec.ofNat 64 job.target.offset)).toNat →
    64 ≤ (p - (before.sp - 64#64)).toNat → out.mem.cells p = before.mem.cells p
  output : ∃ bytes : FieldElement,
    job.returned (fieldImage before.mem before.sp) bytes ∧
      fieldImage out.mem out.sp = (fieldImage before.mem before.sp).store job.target bytes

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

attribute [local irreducible] runDecoded

private theorem store_readable (mem : Arm64.Memory) (address : BitVec 64) (value : Words)
    (p : BitVec 64) (n : Nat) (read : mem.canRead p n = true) :
    (storeWords mem address value).canRead p n = true := by
  unfold storeWords
  iterate 4 apply canRead_write64
  exact read

private theorem stores_outside (mem : Arm64.Memory) (address : BitVec 64) (value : Words)
    (p : BitVec 64) (outside : 32 ≤ (p - address).toNat) :
    (storeWords mem address value).cells p = mem.cells p := by
  let words := Crypto.X25519.Invert.ARM64.nthWord value
  have writes : storeWords mem address value = Crypto.HMACSHA256.ARM64.writeWords mem address words 4 := by
    simp [storeWords, Crypto.HMACSHA256.ARM64.writeWords, words, Crypto.X25519.Invert.ARM64.nthWord]
  rw [writes]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ outside

private theorem finish_field {job : Work} {before called out : Arm64.State} {value : Words}
    (field : job.returned (fieldImage before.mem before.sp) value.bytes)
    (pc : out.pc = called.readReg64 .lr) (sp : out.sp = before.sp)
    (status : out.status = called.status)
    (memory : out.mem = storeWords before.mem (before.sp + BitVec.ofNat 64 job.target.offset) value) :
    WorkEffect job before called out := by
  refine ⟨pc, sp, status, ?_, ?_, value.bytes, field, ?_⟩
  · rw [memory]
    exact store_readable _ _ _
  · intro p outside _
    rw [memory]
    exact stores_outside _ _ _ _ outside
  · rw [memory, sp, fieldImage_store]

private theorem inputBytes (before called : Arm64.State) (slot : Slot) (register : Arm64.Reg)
    (mem : called.mem = before.mem)
    (addr : called.readReg64 register = before.sp + BitVec.ofNat 64 slot.offset) :
    (readWords called.mem (called.readReg64 register)).bytes = fieldImage before.mem before.sp slot := by
  rw [mem, addr]
  rfl

theorem add_call {base : BitVec 64} {before called : Arm64.State} {dest l r : Slot}
    (pc : called.pc = base) (live : called.status = .Running)
    (loaded : (Crypto.Ed25519.Add.ARM64.image base).CodeLoaded called.mem)
    (slots : StackSlots before) (memory : called.mem = before.mem) (sp : called.sp = before.sp)
    (arguments : (CallPlan.work (.add dest l r)).arguments before called) :
    let job := Work.add dest l r
    let out := runDecoded (WorkCode job) called
    (∃ events, Replay (WorkImage job base) called (WorkCode job) events out) ∧
      WorkEffect job before called out ∧ RegisterFrame nativeSaved called out := by
  obtain ⟨⟨arg0, arg1⟩, arg2⟩ := arguments
  have operands := Slot.operands slots memory arg0 arg1 arg2
  obtain ⟨outMemory, ret, outStack, status, _, sum⟩ := Crypto.Ed25519.Add.ARM64.serial called operands
  have trace := Crypto.Ed25519.Add.ARM64.native_trace pc live loaded operands
  have frame := Crypto.Ed25519.Add.ARM64.frame called
  let left := readWords called.mem (called.readReg64 .x0)
  let right := readWords called.mem (called.readReg64 .x1)
  let answer := Crypto.X25519.Add.addLastCarry38 (Crypto.X25519.Add.addCarry38 (Crypto.X25519.Add.addLimbs left right))
  have result : Crypto.X25519.Add.RepresentsSum left.bytes right.bytes answer.bytes := sum
  have field : (Work.add dest l r).returned (fieldImage before.mem before.sp) answer.bytes := by
    change Crypto.X25519.Add.RepresentsSum (fieldImage before.mem before.sp l) (fieldImage before.mem before.sp r) answer.bytes
    rw [← inputBytes before called l .x0 memory arg0, ← inputBytes before called r .x1 memory arg1]
    exact result
  have stored : (runDecoded Crypto.Ed25519.Add.ARM64.program called).mem =
      storeWords before.mem (before.sp + BitVec.ofNat 64 dest.offset) answer := by
    change called.readReg64 .x2 = before.sp + BitVec.ofNat 64 dest.offset at arg2
    rw [← arg2, ← memory]
    exact outMemory
  exact ⟨trace, finish_field field ret (outStack.trans sp) status stored, frame⟩

theorem sub_call {base : BitVec 64} {before called : Arm64.State} {dest l r : Slot}
    (pc : called.pc = base) (live : called.status = .Running)
    (loaded : (Crypto.Ed25519.Sub.ARM64.image base).CodeLoaded called.mem)
    (slots : StackSlots before) (memory : called.mem = before.mem) (sp : called.sp = before.sp)
    (arguments : (CallPlan.work (.sub dest l r)).arguments before called) :
    let job := Work.sub dest l r
    let out := runDecoded (WorkCode job) called
    (∃ events, Replay (WorkImage job base) called (WorkCode job) events out) ∧
      WorkEffect job before called out ∧ RegisterFrame nativeSaved called out := by
  obtain ⟨⟨arg0, arg1⟩, arg2⟩ := arguments
  have baseOps := Slot.operands slots memory arg0 arg1 arg2
  have operands : Crypto.Ed25519.Sub.ARM64.Operands called := ⟨baseOps.left, baseOps.right, baseOps.writable⟩
  obtain ⟨outMemory, ret, outStack, status, _, difference⟩ := Crypto.Ed25519.Sub.ARM64.serial called operands
  have trace := Crypto.Ed25519.Sub.ARM64.native_trace pc live loaded operands
  have frame := Crypto.Ed25519.Sub.ARM64.frame called
  let left := readWords called.mem (called.readReg64 .x0)
  let right := readWords called.mem (called.readReg64 .x1)
  let answer := Crypto.Curve25519Sub.subLastBorrow38 (Crypto.Curve25519Sub.subBorrow38 (Crypto.Curve25519Sub.subLimbs left right))
  have result : Crypto.Reference.Curve25519Sub.RepresentsDifference left.bytes right.bytes answer.bytes := difference
  have field : (Work.sub dest l r).returned (fieldImage before.mem before.sp) answer.bytes := by
    change Crypto.Reference.Curve25519Sub.RepresentsDifference (fieldImage before.mem before.sp l) (fieldImage before.mem before.sp r) answer.bytes
    rw [← inputBytes before called l .x0 memory arg0, ← inputBytes before called r .x1 memory arg1]
    exact result
  have stored : (runDecoded Crypto.Ed25519.Sub.ARM64.program called).mem =
      storeWords before.mem (before.sp + BitVec.ofNat 64 dest.offset) answer := by
    change called.readReg64 .x2 = before.sp + BitVec.ofNat 64 dest.offset at arg2
    rw [← arg2, ← memory]
    exact outMemory
  exact ⟨trace, finish_field field ret (outStack.trans sp) status stored, frame⟩

theorem scale_call {base : BitVec 64} {before called : Arm64.State} {dest l : Slot}
    (pc : called.pc = base) (live : called.status = .Running)
    (loaded : (Crypto.X25519.MulA24.ARM64.image base).CodeLoaded called.mem)
    (slots : StackSlots before) (memory : called.mem = before.mem) (sp : called.sp = before.sp)
    (arguments : (CallPlan.work (.scale dest l)).arguments before called) :
    let job := Work.scale dest l
    let out := runDecoded (WorkCode job) called
    (∃ events, Replay (WorkImage job base) called (WorkCode job) events out) ∧
      WorkEffect job before called out ∧ RegisterFrame nativeSaved called out := by
  obtain ⟨arg0, arg1⟩ := arguments
  have operands : Crypto.X25519.MulA24.ARM64.Operands called := by
    constructor
    · intro i
      rw [memory, arg0]
      exact slots.reads l i
    · intro i
      rw [memory, arg1]
      exact slots.writes dest i
  obtain ⟨outMemory, ret, outStack, status, _, scaled⟩ := Crypto.X25519.MulA24.ARM64.serial called operands
  have trace := Crypto.X25519.MulA24.ARM64.native_trace pc live loaded operands
  have frame := Crypto.X25519.MulA24.ARM64.frame called
  let left := readWords called.mem (called.readReg64 .x0)
  let answer := Crypto.X25519.MulA24.result left
  have result : Crypto.X25519.MulA24.RepresentsScale left.bytes answer.bytes := scaled
  have field : (Work.scale dest l).returned (fieldImage before.mem before.sp) answer.bytes := by
    change Crypto.X25519.MulA24.RepresentsScale (fieldImage before.mem before.sp l) answer.bytes
    rw [← inputBytes before called l .x0 memory arg0]
    exact result
  have stored : (runDecoded Crypto.X25519.MulA24.ARM64.program called).mem =
      storeWords before.mem (before.sp + BitVec.ofNat 64 dest.offset) answer := by
    change called.readReg64 .x1 = before.sp + BitVec.ofNat 64 dest.offset at arg1
    rw [← arg1, ← memory]
    exact outMemory
  exact ⟨trace, finish_field field ret (outStack.trans sp) status stored, frame⟩

theorem mul_call {base : BitVec 64} {before called : Arm64.State} {dest l r : Slot}
    (pc : called.pc = base) (live : called.status = .Running)
    (loaded : (Crypto.X25519.Mul.Standard.ARM64.image base).CodeLoaded called.mem)
    (slots : StackSlots before) (memory : called.mem = before.mem) (sp : called.sp = before.sp)
    (aligned : called.spAligned = true)
    (stack : Crypto.X25519.Mul.Standard.ARM64.StackRead called.mem (Crypto.X25519.Mul.Standard.ARM64.scratch called) ∧
      Crypto.X25519.Mul.Standard.ARM64.StackWrite called.mem (Crypto.X25519.Mul.Standard.ARM64.scratch called))
    (arguments : (CallPlan.work (.mul dest l r)).arguments before called) :
    let job := Work.mul dest l r
    let out := runDecoded (WorkCode job) called
    (∃ events, Replay (WorkImage job base) called (WorkCode job) events out) ∧
      WorkEffect job before called out ∧ RegisterFrame nativeSaved called out := by
  obtain ⟨⟨arg0, arg1⟩, arg2⟩ := arguments
  have baseOps := Slot.operands slots memory arg0 arg1 arg2
  have operands : Crypto.X25519.Mul.Standard.ARM64.Operands called := ⟨baseOps.left, baseOps.right, baseOps.writable⟩
  have effect := Crypto.X25519.Mul.Standard.ARM64.serial_effect called operands aligned stack
  have trace := Crypto.X25519.Mul.Standard.ARM64.native_trace pc live loaded operands aligned stack
  have frame := Crypto.X25519.Mul.Standard.ARM64.frame called
  let answer := Crypto.X25519.Mul.Standard.ARM64.resultWords called
  have sp' := effect.stack.trans sp
  refine ⟨trace, ⟨effect.ret, sp', effect.status, ?_, ?_, answer.bytes, ?_, ?_⟩, frame⟩
  · intro p n readable
    change (runDecoded Crypto.X25519.Mul.Standard.ARM64.program called).mem.canRead p n = true

    rw [effect.memory]
    apply store_readable
    unfold Crypto.X25519.Mul.Standard.ARM64.stackImage
    apply Crypto.HMACSHA256.ARM64.writeWords_canRead
    rwa [memory]
  · intro p outsideTarget outsideStack
    change (runDecoded Crypto.X25519.Mul.Standard.ARM64.program called).mem.cells p = _
    rw [effect.memory, arg2]
    exact (stores_outside _ _ _ _ outsideTarget).trans
      ((Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (by
        rw [Crypto.X25519.Mul.Standard.ARM64.scratch, sp]
        exact outsideStack)).trans (congrArg (fun m : Arm64.Memory => m.cells p) memory))
  · change Crypto.X25519.Mul.RepresentsProduct (fieldImage before.mem before.sp l)
      (fieldImage before.mem before.sp r) answer.bytes
    rw [← inputBytes before called l .x0 memory arg0, ← inputBytes before called r .x1 memory arg1]
    change Crypto.X25519.Mul.RepresentsProduct
      (Crypto.X25519.Mul.Standard.ARM64.inputLeft called).bytes
      (Crypto.X25519.Mul.Standard.ARM64.inputRight called).bytes
      (Crypto.X25519.Mul.Standard.ARM64.resultWords called).bytes
    exact Crypto.X25519.Mul.Standard.ARM64.result_reference called
  · change fieldImage (runDecoded Crypto.X25519.Mul.Standard.ARM64.program called).mem
      (runDecoded Crypto.X25519.Mul.Standard.ARM64.program called).sp = _
    rw [sp', effect.memory, arg2, fieldImage_store]
    unfold Crypto.X25519.Mul.Standard.ARM64.stackImage Crypto.X25519.Mul.Standard.ARM64.scratch
    rw [sp, memory]
    exact congrArg (fun words : FieldImage => words.store dest answer.bytes)
      (fieldImage_callee_scratch before.mem before.sp
        (Crypto.X25519.Mul.productWord (Crypto.X25519.Mul.Standard.ARM64.inputLeft called)
          (Crypto.X25519.Mul.Standard.ARM64.inputRight called)))

end Crypto.X25519.Ladder.ARM64
