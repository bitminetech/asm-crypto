import Proofs.SHA512Blocks.RISCV64OrdinaryDescriptor
import Proofs.Ed25519PublicKey.RISCV64NativeLocality

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Branch Instruction Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase BorrowedSailTrace PermittedNativeTrace)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

private theorem permittedTrace {P : Addr → Prop} {s out events} (trace : BorrowedSailTrace P s events out) :
    PermittedNativeTrace s events out := by
  induction trace with
  | nil => exact .nil _
  | step one rest ih => exact .step _ one.permitted.permitted ih

theorem ordinarySavedEncoding {base : Addr} (c : Invocation base) :
    EncodedByteList c.updateSaved.mem (c.updateSaved.reg 11#5) c.message := by
  rw [(ordinarySavedRegs c).2.2]
  refine c.encoded.preserved c.caller.memory.layout c.caller.memory.extent c.caller.memory.inputValid ?_
  intro p h
  obtain ⟨_, native⟩ := ordinarySavedBorrowed c
  have blocked : ((c.view.mem.perm p).w && !(c.view.mem.perm p).x) = false := by
    cases bit : ((c.view.mem.perm p).w && !(c.view.mem.perm p).x)
    · rfl
    · rcases c.scoped.write p bit with output | stack
      · exact (c.caller.memory.digestInput p ⟨output, h⟩).elim
      · exact (c.caller.memory.frameInput p ⟨stack, h⟩).elim
  exact (permittedTrace native).readOnly p blocked

private theorem savedCountDelta (s : Addr) (i : Fin 8) :
    104 ≤ (s - 320#64 + 64#64 + BitVec.ofNat 64 i.val - (s - 432#64)).toNat := by
  have address (p k : Addr) : p - 320#64 + 64#64 + k - (p - 432#64) = k + 176#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      p + -320#64 + 64#64 + k + (-p + 432#64) = (p + -p) + (k + (432#64 + -320#64 + 64#64)) := by ac_rfl
      _ = _ := by rw [← BitVec.sub_eq_add_neg p p, BitVec.sub_self, BitVec.zero_add]; rfl
  rw [address]
  exact (show ∀ j : Fin 8, 104 ≤ (BitVec.ofNat 64 j.val + 176#64).toNat by decide +kernel) i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem ordinarySavedCount {base : Addr} (c : Invocation base) :
    c.updateSaved.mem.read64 (c.updateSaved.reg 10#5 + 64#64) = 0#64 := by
  let s := c.view
  let up := updateEntry c.view
  let initial := initEntry s
  let count := s.reg 2#5 - 320#64 + 64#64
  have first := wrapperInitSail_fromCaller c
  have context : initial.reg 10#5 = s.reg 2#5 - 320#64 := by
    have regs := (caller_enter_execution s 208).1
    have stack : (wrapperEntered s).reg 2#5 = (s.put 2#5 (reservedStack s 208)).reg 2#5 := by
      unfold wrapperEntered CPU.reg
      rw [regs]
    exact (seedWrapperInit_effect (wrapperEntered s)).1.ctx.trans (stack.trans (by simp [reservedStack]))
  have zero : (initialized s).mem.read64 count = 0#64 :=
    (congrArg (fun q => (initialized s).mem.read64 (q + 64#64)) context).symm.trans (seedInitCall_result initial first.data).zero
  have saved : c.updateSaved.mem = _ := (caller_enter_execution up 0).2.2
  have intact : up.mem = (initialized s).mem := (seedWrapperUpdate_effect (initialized s)).1.mem
  have loc : savedBase up = s.reg 2#5 - 432#64 := by
    rw [savedBase, show up.reg 2#5 = _ from (ordinaryUpdateCursor c).2.2.1, BitVec.sub_sub]
    rfl
  refine (congrArg (fun q => c.updateSaved.mem.read64 (q + 64#64)) (ordinarySavedRegs c).2.1).trans ?_
  apply Eq.trans _ zero
  apply read64_eq_of_cells
  intro i
  let p := count + BitVec.ofNat 64 i.val
  have keep := writeWords_outside up.mem (savedBase up) (fun k => up.reg (frameSlot k).register) 13 p
    (by rw [loc]; exact savedCountDelta (s.reg 2#5) i)
  exact (congrArg (fun m : Arm64.Memory => m.cells p) saved).trans
    (keep.trans (congrArg (fun m : Arm64.Memory => m.cells p) intact))

theorem descriptorEffect (s : CPU) (count : Addr)
    (prior : s.mem.read64 (s.reg 10#5 + 64#64) = 0#64)
    (requested : s.mem.read64 (s.reg 11#5 + 16#64) = count) :
    let out := execute updateDescriptorCode s
    out.reg 18#5 = count ∧ out.reg 8#5 = s.reg 10#5 ∧ out.reg 9#5 = seedUpdateInput s ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.pc + 110#64 ∧ out.mem = s.mem.write64 (s.reg 10#5 + 64#64) count := by
  have lengthRaw : s.mem.read64 (s.regs[11] + 16#64) = count := by simpa [CPU.reg] using requested
  have emptyRaw : s.mem.read64 (s.regs[10] + 64#64) = 0#64 := by simpa [CPU.reg] using prior
  simp (config := {decide := true}) [updateDescriptorCode, seedUpdateInitial, seedUpdateInput, execute, Crypto.SHA512Block.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, CPU.put,
    CPU.advance, CPU.write, CPU.reg, Width.load, Width.store, lengthRaw, emptyRaw, BitVec.add_assoc]

theorem gateEffect (s : CPU) :
    let out := execute skipBlocksCode s
    let k := s.reg 18#5 >>> 7
    out.reg 12#5 = k ∧ out.reg 18#5 = s.reg 18#5 ∧ out.reg 8#5 = s.reg 8#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem ∧
      out.pc = s.pc + (if k = 0#64 then 24#64 else 6#64) := by
  by_cases empty : s.regs[18] >>> 7 = 0#64 <;>
    simp (config := {decide := true}) [skipBlocksCode, seedUpdateCheckBlocks, execute, Crypto.SHA512Block.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Branch.taken, CPU.put, CPU.advance, CPU.reg, empty, BitVec.add_assoc]

set_option maxRecDepth 8192 in
def ordinaryUpdateGate {base : Addr} (c : Invocation base) :
    SegmentAccess skipBlocksImage skipBlocksCode (described (updateEntry c.view)) (gated (updateEntry c.view)) := by
  let s := updateEntry c.view
  let desc := described s
  let pre := update.take 48
  let post := update.drop 50
  have first := wrapperInitSail_fromCaller c
  have entry := c.codeSlice update 176 (byteLength update + 2) (by decide +kernel) (by decide +kernel)
    (by omega) c.caller.code.updateCode
  have afterInit := initializedKeepsText first entry
  have a := afterInit.segment (ordinaryUpdateArgs c) seedWrapper_updateArgs_checked.1 rfl
  have b := a.segment (ordinaryUpdateSave c) save_checked.1 rfl
  have text := b.segment (ordinaryUpdateDescriptor c) updateDescriptorChecked.1 rfl
  have native := descriptorEffect c.updateSaved _ (ordinarySavedCount c) (ordinarySavedEncoding c).count
  have pc : desc.pc = base + 176#64 + 138#64 := by
    rw [show desc.pc = _ from native.2.2.2.2.1, (ordinarySavedRegs c).1, BitVec.add_assoc]
    rfl
  have even : desc.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.add_assoc, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have := c.caller.imageAligned
    change (base.toNat + 314) % 2 = 0
    omega
  have split : pre ++ skipBlocksImage ++ post = update := by decide +kernel
  have start : desc.pc = base + 176#64 + BitVec.ofNat 64 (byteLength pre) := pc
  have none : dataEvents skipBlocksCode desc = [] := rfl
  exact segmentFromLoadedText (base + 176#64) pre skipBlocksImage post skipBlocksCode start even
    (by rw [split]; exact text.loaded) (byteLength update + 2) text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by rw [none]; simp) (by rw [none]; simp)

theorem ordinaryUpdateGate_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (gated (updateEntry c.view)) := by
  obtain ⟨before, path⟩ := ordinarySavedBorrowed c
  have d : ScopedSeedPhase c.memory.scope c.updateSaved (described (updateEntry c.view)) :=
    ScopedSeedPhase.segment (ordinaryUpdateDescriptor c) updateDescriptorChecked.1 updateDescriptorChecked.2 updateDescriptorBound
  have g : ScopedSeedPhase c.memory.scope (described (updateEntry c.view)) (gated (updateEntry c.view)) :=
    ScopedSeedPhase.segment (ordinaryUpdateGate c) skipBlocksChecked.1 skipBlocksChecked.2 skipBlocksBound
  obtain ⟨through, native⟩ := BorrowedPhase.fromSeed (d.trans g) (c.scoped.preserved path.permissions)
  exact ⟨before ++ through, path.append native⟩

structure OrdinaryGateView (base : Addr) (c : Invocation base) : Prop where
  count : fullCount (updateEntry c.view) = BitVec.ofNat 64 c.message.bytes.size >>> 7
  cursor : (gated (updateEntry c.view)).pc =
    if fullCount (updateEntry c.view) = 0#64 then base + 338#64 else base + 320#64
  stack : (gated (updateEntry c.view)).reg 2#5 = c.view.reg 2#5 - 432#64
  context : (gated (updateEntry c.view)).reg 8#5 = c.view.reg 2#5 - 320#64
  source : (gated (updateEntry c.view)).reg 9#5 = c.view.reg 10#5 + BitVec.ofNat 64 c.message.offset
  length : (gated (updateEntry c.view)).reg 18#5 = BitVec.ofNat 64 c.message.bytes.size

set_option maxRecDepth 8192 in
theorem ordinaryUpdateGate_view {base : Addr} (c : Invocation base) : OrdinaryGateView base c := by
  let s := c.updateSaved
  let initial := updateEntry c.view
  let d := described initial
  let g := gated initial
  have raw := ordinarySavedRegs c
  have parsed := ordinarySavedEncoding c
  have desc := descriptorEffect s _ (ordinarySavedCount c) parsed.count
  have gate := gateEffect d
  have stack : s.reg 2#5 = c.view.reg 2#5 - 432#64 := by
    have sameReg : s.reg 2#5 = (initial.put 2#5 (reservedStack initial 0)).reg 2#5 := by
      unfold CPU.reg
      rw [show s.regs = _ from (caller_enter_execution initial 0).1]
    rw [sameReg, Crypto.RISCV64.reg_put]
    simp only [show (2#5 : BitVec 5) ≠ 0#5 by decide, if_neg, if_pos rfl, reservedStack]
    rw [show initial.reg 2#5 = _ from (ordinaryUpdateCursor c).2.2.1, BitVec.sub_sub]
    rfl
  have source : seedUpdateInput s = c.view.reg 10#5 + BitVec.ofNat 64 c.message.offset :=
    congrArg₂ (· + ·) raw.2.2 parsed.offset
  have count : fullCount initial = BitVec.ofNat 64 c.message.bytes.size >>> 7 :=
    gate.1.trans (congrArg (fun v : Addr => v >>> 7) desc.1)
  refine ⟨count, ?_, gate.2.2.2.2.1.trans (desc.2.2.2.1.trans stack), gate.2.2.1.trans (desc.2.1.trans raw.2.1),
    gate.2.2.2.1.trans (desc.2.2.1.trans source), gate.2.1.trans desc.1⟩
  have dPC : d.pc = base + 314#64 := by
    rw [show d.pc = _ from desc.2.2.2.2.1, raw.1, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [show g.pc = _ from gate.2.2.2.2.2.2, dPC, ← show fullCount initial = _ from gate.1]
  split <;> rw [BitVec.add_assoc] <;> rfl

end Crypto.SHA512Blocks.RISCV64.Caller
