import Proofs.SHA512OneShot.ARM64FinalClear
import Proofs.SHA512OneShot.ARM64PadBlock
import Proofs.SHA512OneShot.ARM64CompressorResult
import Proofs.SHA512OneShot.ARM64UpdateBlocks

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta)
open Crypto.Reference.SHA512Block (Word Block compress)
open Crypto.SHA512Block.ARM64 (seedSkipCode inputHash hashAddress digestWord)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def decidePadding (s : Arm64.State) := runDecoded seedSkipCode s
def enterExtraBlock (s : Arm64.State) := runDecoded extraBlockCall (decidePadding s)
def returnExtraBlock (s : Arm64.State) := runCompressor 1 (enterExtraBlock s)
def clearAfterExtra (s : Arm64.State) := runDecoded clearIndex (returnExtraBlock s)
def prepareLength (s : Arm64.State) (n : Nat) :=
  if n < 112 then decidePadding s else clearPrefix (clearAfterExtra s) 14

structure ExtraCallView (s out : Arm64.State) : Prop where
  cursor : out.pc = s.pc + 148#64
  ret : out.readReg64 .lr = s.pc + 16#64
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  hash : out.readReg64 .x0 = s.readReg64 .x19
  source : out.readReg64 .x1 = s.readReg64 .x21
  count : out.readReg64 .x2 = 1#64
  stack : out.sp = s.sp
  memory : out.mem = s.mem

theorem extraCall_effect (s : Arm64.State) : ExtraCallView s (runDecoded extraBlockCall s) := by
  constructor <;>
    simp (config := {decide := true}) [extraBlockCall, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execMoveWide, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

private theorem clearIndex_effect (s : Arm64.State) :
    runDecoded clearIndex s = (s.writeReg64 .x10 0#64).setPC (s.pc + 4#64) := by
  rfl

structure PrepareLengthInput (s : Arm64.State) (count : Word) (block : Block) : Prop where
  bytes : s.readReg64 .x9 = count
  layout : s.readReg64 .x21 = s.readReg64 .x19 + 72#64
  prepared : 112 ≤ count.toNat % 128 → LoopInputs [block] (prepared (enterExtraBlock s))
  grant : 112 ≤ count.toNat % 128 → ∀ i : Fin 14, (clearAfterExtra s).mem.canWrite
    ((clearAfterExtra s).readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure PrepareLengthResult (s out : Arm64.State) (count : Word) : Prop where
  cursor : out.pc = s.pc + 48#64
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  outside : ∀ p, (112 ≤ count.toNat % 128 → 640 ≤ (p - (s.sp - 640#64)).toNat) →
    64 ≤ (p - s.readReg64 .x19).toNat → 112 ≤ (p - s.readReg64 .x21).toNat →
      out.mem.cells p = s.mem.cells p

private theorem clearReg (s : Arm64.State) (r : Arm64.Reg) (index : BitVec 5)
    (view : ∀ u : Arm64.State, u.readReg64 r = u.regs.regs index)
    (apart : index ≠ 10#5) : (runDecoded clearIndex s).readReg64 r = s.readReg64 r := by
  rw [clearIndex_effect, view, view]
  change (if index = 10#5 then 0#64 else s.regs.regs index) = _
  rw [if_neg apart]

private theorem clearMem (s : Arm64.State) : (runDecoded clearIndex s).mem = s.mem := rfl
private theorem clearPC (s : Arm64.State) : (runDecoded clearIndex s).pc = s.pc + 4#64 := rfl
private theorem clearSP (s : Arm64.State) : (runDecoded clearIndex s).sp = s.sp := rfl

private theorem clearFollow (s done : Arm64.State) (count : Word)
    (frame : done.sp = s.sp) (returned : done.pc = s.pc + 28#64)
    (dst : done.readReg64 .x20 = s.readReg64 .x20) (ctx : done.readReg64 .x19 = s.readReg64 .x19)
    (buf : done.readReg64 .x21 = s.readReg64 .x21)
    (grant : ∀ i : Fin 14, (runDecoded clearIndex done).mem.canWrite
      ((runDecoded clearIndex done).readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (kept : ∀ p, 640 ≤ (p - (s.sp - 640#64)).toNat → 64 ≤ (p - s.readReg64 .x19).toNat →
      done.mem.cells p = s.mem.cells p)
    (long : 112 ≤ count.toNat % 128) :
    PrepareLengthResult s (clearPrefix (runDecoded clearIndex done) 14) count := by
  let opened := runDecoded clearIndex done
  have input : opened.readReg64 .x10 = 0#64 := rfl
  have cleared := clearPrefix_effect opened input grant 14 (by decide)
  have pc : opened.pc = s.pc + 32#64 := by
    rw [show opened.pc = _ from clearPC done, returned, BitVec.add_assoc]
    rfl
  have buffer : opened.readReg64 .x21 = s.readReg64 .x21 :=
    (clearReg done .x21 21#5 (fun _ => rfl) (by decide)).trans buf
  refine ⟨?_, cleared.context.trans ((clearReg done .x19 19#5 (fun _ => rfl) (by decide)).trans ctx),
    cleared.buffer.trans buffer, cleared.output.trans ((clearReg done .x20 20#5 (fun _ => rfl) (by decide)).trans dst),
    cleared.stack.trans ((clearSP done).trans frame), ?_⟩
  · rw [cleared.cursor, if_pos rfl, pc, BitVec.add_assoc]
    rfl
  · intro p compressed hash apart
    rw [cleared.memory, buffer, writeWords_outside _ _ _ _ _ apart, show opened.mem = _ from clearMem done]
    exact kept p (compressed long) hash

private theorem singleExtra (s : Arm64.State) (block : Block) (ready : LoopInputs [block] (prepared s))
    (count : s.readReg64 .x2 = 1#64) : CompressorResult s (runCompressor 1 s) [block] :=
  runCompressor_result [block] s ready count

attribute [local irreducible] runCompressor

set_option maxRecDepth 8192 in
theorem prepareLength_result (s : Arm64.State) (count : Word) (block : Block)
    (ready : PrepareLengthInput s count block) :
    PrepareLengthResult s (prepareLength s (count.toNat % 128)) count := by
  let branch := decidePadding s
  have select := padBranch_effect s count ready.bytes
  by_cases short : count.toNat % 128 < 112
  · rw [prepareLength, if_pos short]
    exact ⟨select.pc.trans (by rw [if_pos short]), select.context, select.buffer, select.output, select.stack,
      fun p _ _ _ => congrArg (fun m => m.cells p) select.memory⟩
  · rw [prepareLength, if_neg short]
    have long := Nat.le_of_not_gt short
    let target := enterExtraBlock s
    let done := runCompressor 1 target
    have called := extraCall_effect branch
    have result := singleExtra target block (ready.prepared long) called.count
    have dst : done.readReg64 .x20 = s.readReg64 .x20 :=
      (result.registers.regs 20 (by decide)).trans (called.output.trans select.output)
    have buf : done.readReg64 .x21 = s.readReg64 .x21 :=
      (result.registers.regs 21 (by decide)).trans (called.buffer.trans select.buffer)
    have ctx : done.readReg64 .x19 = s.readReg64 .x19 :=
      (result.registers.regs 19 (by decide)).trans (called.context.trans select.context)
    have startStack : target.sp = s.sp := called.stack.trans select.stack
    have frame : done.sp = s.sp := result.stack.trans startStack
    have returned : done.pc = s.pc + 28#64 := by
      rw [show done.pc = _ from result.cursor, show target.readReg64 .lr = _ from called.ret,
        show branch.pc = _ from select.pc, if_neg short, BitVec.add_assoc]
      rfl
    have kept (p : Word) (frame : 640 ≤ (p - (s.sp - 640#64)).toNat)
        (hash : 64 ≤ (p - s.readReg64 .x19).toNat) : done.mem.cells p = s.mem.cells p := by
      have link : done.mem.cells p = target.mem.cells p := by
        exact result.outside p (by rw [startStack]; exact frame)
          (by rw [show hashAddress target = _ from called.hash, show branch.readReg64 .x19 = _ from select.context]; exact hash)
      have next : target.mem = branch.mem := called.memory
      have nextCell : target.mem.cells p = branch.mem.cells p := congrArg (fun m => m.cells p) next
      have prevCell : branch.mem.cells p = s.mem.cells p := congrArg (fun m => m.cells p) select.memory
      exact link.trans (nextCell.trans prevCell)
    unfold clearAfterExtra returnExtraBlock
    exact clearFollow s done count frame returned dst ctx buf (ready.grant long) kept long

theorem updateHash_at (s : Arm64.State) (i : Fin 8) :
    (updateHash s).words.get i = s.mem.read64 (s.readReg64 .x19 + wordOffset i.val) := by
  fin_cases i <;> rfl

private theorem inputHash_at (s : Arm64.State) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.read64 (hashAddress s + wordOffset i.val) := by
  fin_cases i <;> rfl

private theorem bufferSeparation (base : Word) (i j : Fin 8) :
    112 ≤ (base + wordOffset i.val + BitVec.ofNat 64 j.val - (base + 72#64)).toNat := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]
  exact (show ∀ i j : Fin 8, 112 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat
    by decide +kernel) i j

set_option maxRecDepth 8192 in
theorem prepareLength_hash (s : Arm64.State) (count : Word) (block : Block)
    (ready : PrepareLengthInput s count block) :
    updateHash (prepareLength s (count.toNat % 128)) =
      if count.toNat % 128 < 112 then updateHash s else compress block (updateHash s) := by
  let branch := decidePadding s
  have select := padBranch_effect s count ready.bytes
  have layout := prepareLength_result s count block ready
  by_cases short : count.toNat % 128 < 112
  · rw [prepareLength, if_pos short, if_pos short]
    apply stateWords_injective
    apply Vector.ext
    intro i h
    change (updateHash branch).words.get ⟨i, h⟩ = (updateHash s).words.get ⟨i, h⟩
    rw [updateHash_at, updateHash_at, show branch.mem = _ from select.memory, show branch.readReg64 .x19 = _ from select.context]
  · rw [if_neg short]
    let target := enterExtraBlock s
    let returned := runCompressor 1 target
    let opened := runDecoded clearIndex returned
    let out := clearPrefix opened 14
    have long := Nat.le_of_not_gt short
    have call := extraCall_effect branch
    have core := singleExtra target block (ready.prepared long) call.count
    have clear := clearPrefix_effect opened (by rfl) (ready.grant long) 14 (by decide)
    have ctx : hashAddress target = s.readReg64 .x19 := call.hash.trans select.context
    have openedContext : opened.readReg64 .x19 = s.readReg64 .x19 := by
      exact (clearReg returned .x19 19#5 (fun _ => rfl) (by decide)).trans
        ((core.registers.regs 19 (by decide)).trans (call.context.trans select.context))
    have openedBuffer : opened.readReg64 .x21 = s.readReg64 .x21 := by
      exact (clearReg returned .x21 21#5 (fun _ => rfl) (by decide)).trans
        ((core.registers.regs 21 (by decide)).trans (call.buffer.trans select.buffer))
    have compressed : inputHash returned = compress block (inputHash target) := core.hash
    have memory : target.mem = s.mem := call.memory.trans select.memory
    have before : inputHash target = updateHash s := by
      apply stateWords_injective
      apply Vector.ext
      intro i h
      change (inputHash target).words.get ⟨i, h⟩ = (updateHash s).words.get ⟨i, h⟩
      rw [inputHash_at, updateHash_at, ctx, memory]
    have root : hashAddress returned = s.readReg64 .x19 := (compressor_context [block] target
      (ready.prepared long) call.count).trans ctx
    have follow : updateHash out = inputHash returned := by
      apply stateWords_injective
      apply Vector.ext
      intro i h
      let k : Fin 8 := ⟨i, h⟩
      change (updateHash out).words.get k = (inputHash returned).words.get k
      rw [updateHash_at, inputHash_at, show out.readReg64 .x19 = _ from clear.context.trans openedContext, root, clear.memory]
      apply read64_eq_of_cells
      intro j
      rw [← show opened.mem = returned.mem from clearMem returned]
      apply writeWords_outside
      rw [openedBuffer, ready.layout]
      exact bufferSeparation _ k j
    rw [prepareLength, if_neg short]
    change updateHash out = _
    exact follow.trans (compressed.trans (congrArg (compress block) before))

end Crypto.SHA512OneShot.ARM64
