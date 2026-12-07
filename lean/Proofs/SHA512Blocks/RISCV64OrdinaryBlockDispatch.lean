import Proofs.SHA512Blocks.RISCV64OrdinaryUpdateGate

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

theorem bufferEffect (s : CPU) :
    let out := execute fullBuffersCode s
    out.pc = s.pc + 10#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 8#5 ∧
      out.reg 11#5 = s.reg 9#5 ∧ out.reg 12#5 = s.reg 12#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [fullBuffersCode, execute, Crypto.SHA512Block.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance,
    CPU.put, CPU.reg, BitVec.add_assoc]

private theorem directOperands (s : CPU) :
    (directEntry s).reg 10#5 = s.reg 10#5 ∧ (directEntry s).reg 11#5 = s.reg 11#5 := by
  simp (config := {decide := true}) [directEntry, directCallCode, storeCount, pointCount, countDispatch,
    execute, Crypto.SHA512Block.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg]

private theorem directFootprint (s : CPU) :
    dataEvents directCallCode s = [.write (s.reg 2#5 + 104#64) .double] := by
  simp (config := {decide := true}) [dataEvents, directCallCode, storeCount, pointCount, countDispatch,
    Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg]

private theorem codeEven (base : Addr) (align : base.toNat % 8 = 0) (off : Addr) (even : off.toNat % 2 = 0) :
    (base + off).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, even]
  omega

private theorem buffersFragment : checkFragment fullBuffersImage 0 fullBuffersCode = true := by decide +kernel

structure OrdinaryBlockDispatch (base : Addr) (c : Invocation base) where
  buffers : SegmentAccess fullBuffersImage fullBuffersCode (gated (updateEntry c.view)) (fullPrepared (updateEntry c.view))
  call : SegmentAccess directCallImage directCallCode (fullPrepared (updateEntry c.view)) (fullEntry (updateEntry c.view))
  pc : (fullEntry (updateEntry c.view)).pc = base + 784#64
  stack : (fullEntry (updateEntry c.view)).reg 2#5 = c.view.reg 2#5 - 432#64
  context : (fullEntry (updateEntry c.view)).reg 10#5 = c.view.reg 2#5 - 320#64
  payload : (fullEntry (updateEntry c.view)).reg 11#5 = c.view.reg 10#5 + BitVec.ofNat 64 c.message.offset
  link : (fullEntry (updateEntry c.view)).reg 1#5 = base + 338#64
  countPointer : (fullEntry (updateEntry c.view)).reg 12#5 = c.view.reg 2#5 - 432#64 + 104#64
  countValue : (fullEntry (updateEntry c.view)).mem.read64 ((fullEntry (updateEntry c.view)).reg 12#5) =
    fullCount (updateEntry c.view)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ordinaryBlockDispatch {base : Addr} (c : Invocation base) (nonzero : fullCount (updateEntry c.view) ≠ 0#64) :
    OrdinaryBlockDispatch base c := by
  let s := updateEntry c.view
  let g := gated s
  let mid := fullPrepared s
  let root := c.memory.frame
  have site := ordinaryUpdateGate_view c
  have gPC : g.pc = base + 176#64 + 144#64 := by
    rw [show g.pc = _ from site.cursor, if_neg nonzero, BitVec.add_assoc]
    rfl
  have first := wrapperInitSail_fromCaller c
  have entry := c.codeSlice update 176 (byteLength update + 2) (by decide +kernel) (by decide +kernel)
    (by omega) c.caller.code.updateCode
  have a := (initializedKeepsText first entry).segment (ordinaryUpdateArgs c) seedWrapper_updateArgs_checked.1 rfl
  have b := a.segment (ordinaryUpdateSave c) save_checked.1 rfl
  have d := b.segment (ordinaryUpdateDescriptor c) updateDescriptorChecked.1 rfl
  have text := d.segment (ordinaryUpdateGate c) skipBlocksChecked.1 rfl
  have even : g.pc.toNat % 2 = 0 := by
    rw [show g.pc = base + 320#64 from site.cursor.trans (if_neg nonzero)]
    exact codeEven base c.caller.imageAligned 320#64 (by decide)
  have sliced : update.take 50 ++ fullBuffersImage ++ update.drop 54 = update := by decide +kernel
  have noData : dataEvents fullBuffersCode g = [] := rfl
  have buffers : SegmentAccess fullBuffersImage fullBuffersCode g mid :=
    segmentFromLoadedText (base + 176#64) (update.take 50) fullBuffersImage (update.drop 54) fullBuffersCode gPC even
      (by rw [sliced]; exact text.loaded) (byteLength update + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by rw [noData]; simp) (by rw [noData]; simp)
  have action := bufferEffect g
  have middlePC : mid.pc = base + 176#64 + 154#64 := by rw [show mid.pc = _ from action.1, gPC, BitVec.add_assoc]; rfl
  have middleSP : mid.reg 2#5 = c.view.reg 2#5 - 432#64 := action.2.1.trans site.stack
  have held := text.segment buffers buffersFragment rfl
  let word := regionSlice root 856 8
  have fit : 856 + 8 ≤ root.bytes := by change 856 + 8 ≤ 1184; decide
  have region := regionSlice_valid root 856 8 c.caller.memory.frameValid fit
  have inside (p : Addr) (h : word.Contains p) : root.Contains p :=
    regionSlice_inside root 856 8 c.caller.memory.frameValid fit p h
  have position : mid.reg 2#5 + 104#64 = word.base := by
    rw [middleSP]
    change c.view.reg 2#5 - 432#64 + 104#64 = c.view.reg 2#5 - 1184#64 + 856#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have window : RAMWindow (mid.reg 2#5 + 104#64) 8 := by
    rw [position]
    exact c.spanRAM word region (by decide : 0 < 8) (fun p h => .inr (.inr (inside p h)))
  have permission : (Access.write (mid.reg 2#5 + 104#64) .double).permitted mid.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · rw [middleSP, BitVec.toNat_add, BitVec.toNat_sub]
      change (((2^64 - 432 + (c.cpu.reg 2#5).toNat) % 2^64 + 104) % 2^64) % 8 = 0
      have := c.caller.stackAligned
      omega
    · rw [position]
      apply (allPerm_true_iff _ _ _ _).mpr
      intro j hj
      have original := c.spanWrite word region (fun p h => .inr (inside p h))
      rw [show mid.mem = g.mem from action.2.2.2.2.2, (ordinaryUpdateGate_borrowed c).permissions]
      exact (allPerm_true_iff _ _ _ _).mp original j hj
  have visits (e : Access) (inList : e ∈ dataEvents directCallCode mid) :
      e.permitted mid.mem = true ∧ RAMWindow e.span.1 e.span.2 := by
    rw [directFootprint, List.mem_singleton] at inList
    subst e
    exact ⟨permission, window⟩
  have midEven : mid.pc.toNat % 2 = 0 := by
    rw [middlePC, BitVec.add_assoc]
    exact codeEven base c.caller.imageAligned 330#64 (by decide)
  have directSplit : update.take 54 ++ directCallImage ++ update.drop 57 = update := by decide +kernel
  have dispatch : SegmentAccess directCallImage directCallCode mid (fullEntry s) :=
    segmentFromLoadedText (base + 176#64) (update.take 54) directCallImage (update.drop 57) directCallCode middlePC midEven
      (by rw [directSplit]; exact held.loaded) (byteLength update + 2) held.ram held.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (visits e h).1) (fun e h => (visits e h).2)
  have called := directCall_effect mid
  have context : (fullEntry s).reg 10#5 = c.view.reg 2#5 - 320#64 :=
    (directOperands mid).1.trans (action.2.2.1.trans site.context)
  have payload : (fullEntry s).reg 11#5 = c.view.reg 10#5 + BitVec.ofNat 64 c.message.offset :=
    (directOperands mid).2.trans (action.2.2.2.1.trans site.source)
  have jump : (fullEntry s).reg 1#5 = base + 338#64 := by
    rw [show (fullEntry s).reg 1#5 = _ from called.link, middlePC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  refine ⟨buffers, dispatch, ?_, called.stack.trans middleSP, context, payload, jump,
    called.countPointer.trans (congrArg (· + 104#64) middleSP), called.countWord.trans action.2.2.2.2.1⟩
  rw [show (fullEntry s).pc = _ from called.target, middlePC, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem ordinaryBlockDispatch_borrowed {base : Addr} (c : Invocation base)
    (nonzero : fullCount (updateEntry c.view) ≠ 0#64) :
    BorrowedPhase c.memory.scope.protected c.view (fullEntry (updateEntry c.view)) := by
  obtain ⟨first, before⟩ := ordinaryUpdateGate_borrowed c
  let site := ordinaryBlockDispatch c nonzero
  obtain ⟨second, after⟩ := BorrowedPhase.fromSeed (fullDispatch_borrowed site.buffers site.call)
    (c.scoped.preserved before.permissions)
  exact ⟨first ++ second, before.append after⟩

end Crypto.SHA512Blocks.RISCV64.Caller
