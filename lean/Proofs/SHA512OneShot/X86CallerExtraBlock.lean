import Proofs.SHA512OneShot.X86CallerPadContents
import Proofs.SHA512OneShot.X86FinalCompressorAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (firstPadBlock tailCount)
open Crypto.SHA512Block.X86_64 (hashAddress digestAddress)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (byteView byteView_read byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def callerPadded (s : Cpu) (m : ByteList) := padBlock (callerFinalizeSaved s m) (m.bytes.size % 128)

private theorem callerLengthFit {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : (BitVec.ofNat 64 m.bytes.size).toNat % 128 = m.bytes.size % 128 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.memory.countFits]

theorem callerPadRegisters {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : PadRegisters (callerFinalizeSaved s m) (callerPadded s m) := by
  have view := pad_registers (callerFinalizeSaved s m) _ (callerPadInput call)
  rw [callerLengthFit call] at view
  exact view

set_option maxRecDepth 8192 in
theorem callerPaddedResult {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    PadResult (callerFinalizeSaved s m) (callerPadded s m) (BitVec.ofNat 64 m.bytes.size) := by
  have view := padBlock_result (callerFinalizeSaved s m) _ (callerPadInput call)
  rw [show padBlock (callerFinalizeSaved s m) ((BitVec.ofNat 64 m.bytes.size).toNat % 128) = callerPadded s m from
    congrArg (padBlock (callerFinalizeSaved s m)) (callerLengthFit call)] at view
  exact view

theorem callerPadded_outside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val) (outside : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) :
    (callerPadded s m).mem.read p = s.mem.read p := by
  have data := callerFinalizeSite call
  apply Eq.trans ((callerPaddedResult call).outside p ?_) (callerFinalizeSaved_outside call p outside)
  rw [data.context]
  have buf : s.regs.get .rsp - 264#64 + 72#64 = s.regs.get .rsp - 1032#64 + 840#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [buf]
  exact frameOffset p _ 840 1032 128 (by decide) (by decide) outside

set_option maxRecDepth 8192 in
theorem callerPadded_count {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    (callerPadded s m).mem.readSize .q ((callerPadded s m).regs.get .rbx + 64#64) = BitVec.ofNat 64 m.bytes.size := by
  rw [(callerPadRegisters call).context, ← (callerPadInput call).countValue, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  apply congrArg (fun byte => some (none, byte))
  apply (callerPaddedResult call).outside
  let ctx := (callerFinalizeSaved s m).regs.get .rdi
  change 128 ≤ (ctx + 64#64 + BitVec.ofNat 64 j.val - (ctx + 72#64)).toNat
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm ctx, BitVec.add_sub_cancel]
  exact (show ∀ j : Fin 8, 128 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j

private theorem callerFirstBlock {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (long : 112 ≤ m.bytes.size % 128) :
    blockFromBytes (byteView (callerPadded s m).mem) ((callerPadded s m).regs.get .r12) = firstPadBlock m.bytes.data := by
  let p := s.regs.get .rsp - 264#64 + 72#64
  have view := callerPaddedResult call
  have final := callerFinalizeSite call
  rw [(callerPadRegisters call).buffer, final.context]
  apply firstPad_fromOctets _ p _ long
  · intro j inside
    rw [byteView_read]
    have keeps := view.tail j ((callerLengthFit call).symm ▸ inside)
    rw [final.context] at keeps
    rw [keeps]
    exact callerFinalizeTail call j inside
  · rw [byteView_read]
    have mark := view.marker
    rwa [final.context, callerLengthFit call] at mark
  · intro j beyond limit
    rw [byteView_read]
    have zero := view.zeros j ((callerLengthFit call).symm ▸ beyond) limit
    rwa [final.context] at zero

set_option maxRecDepth 8192 in
theorem callerOptionalBlock {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    OptionalHashInput (callerPadded s m) (BitVec.ofNat 64 m.bytes.size) (firstPadBlock m.bytes.data) := by
  let pad := callerPadded s m
  let branch := chooseLength pad
  let entry := extraEntry pad
  let count := BitVec.ofNat 64 m.bytes.size
  have final := callerFinalizeSite call
  have padGeometry := callerPadRegisters call
  have shape := callerPaddedResult call
  have pc : pad.rip = base + 459#64 := by
    rw [show pad.rip = _ from shape.cursor, final.pc, BitVec.add_assoc]; rfl
  have ctx : pad.regs.get .rbx = s.regs.get .rsp - 264#64 := padGeometry.context.trans final.context
  have sp : pad.regs.get .rsp = s.regs.get .rsp - 328#64 := padGeometry.stack.trans final.stack
  have buf : pad.regs.get .r12 = s.regs.get .rsp - 264#64 + 72#64 :=
    padGeometry.buffer.trans (congrArg (· + 72#64) final.context)
  have atImage (off : Nat) (bounded : off < 2512) : canonical (base + BitVec.ofNat 64 off) = true :=
    call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid _ bounded))))
  have shortPC : canonical (pad.rip + 50#64) = true := by rw [pc, BitVec.add_assoc]; exact atImage 509 (by decide)
  have length : pad.mem.readSize .q (pad.regs.get .rbx + 64#64) = count := callerPadded_count call
  refine ⟨⟨padGeometry.live, length, fun _ => shortPC, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro _
    rw [pc, BitVec.add_assoc]; exact atImage 672 (by decide)
  · intro long
    have branchView := padBranch_effect pad count padGeometry.live length (fun _ => shortPC)
    have head : branch.rip = base + 473#64 := by
      rw [show branch.rip = _ from branchView.cursor, if_neg (Nat.not_lt_of_ge long), pc, BitVec.add_assoc]
      rfl
    have launch := finalCall_effect branch 183#64 branchView.live (by
      rw [head, BitVec.add_assoc, BitVec.add_assoc]
      exact atImage 672 (by decide))
    have enteredPC : entry.rip = base + 672#64 := by
      rw [show entry.rip = _ from launch.cursor, head, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have stack : entry.regs.get .rsp = s.regs.get .rsp - 336#64 := by
      rw [show entry.regs.get .rsp = _ from launch.stack, show branch.regs.get .rsp = _ from branchView.stack,
        sp, BitVec.sub_sub]; rfl
    have mem : entry.mem = pad.mem.writeSize .q (s.regs.get .rsp - 336#64) (base + 489#64) := by
      rw [show entry.mem = _ from launch.memory, show branch.mem = _ from branchView.memory,
        show branch.regs.get .rsp = _ from branchView.stack, sp, BitVec.sub_sub, head, BitVec.add_assoc]
      rfl
    have source : entry.regs.get .rsi = pad.regs.get .r12 := launch.buffer.trans branchView.buffer
    have blockLong : 112 ≤ m.bytes.size % 128 := by
      rwa [tailCount, callerLengthFit call] at long
    have words : blockFromBytes (byteView entry.mem) (entry.regs.get .rsi) = firstPadBlock m.bytes.data := by
      rw [source]
      refine Eq.trans (blockFromBytes_cells entry.mem pad.mem _ ?_) (callerFirstBlock call blockLong)
      intro j bound
      rw [mem]
      apply store64_outside
      rw [buf, BitVec.add_assoc, moveBase, ← BitVec.add_assoc]
      change 8 ≤ (144#64 + BitVec.ofNat 64 j).toNat
      rw [BitVec.toNat_add, show (144#64).toNat = 144 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : 144 + j < 2^64)]
      omega
    refine finalCompressor_admission call _ ⟨enteredPC, stack, launch.hash.trans (branchView.context.trans ctx),
      source.trans buf, launch.one, launch.live, ?_, ?_, words⟩
    · rw [mem, stack, read64_write64]
      exact atImage 489 (by decide)
    · intro p outside
      rw [mem, store64_outside]
      · exact callerPadded_outside call p outside
      · have loc : s.regs.get .rsp - 336#64 = s.regs.get .rsp - 1032#64 + 696#64 := by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        rw [loc]
        exact frameOffset p _ 696 1032 8 (by decide) (by decide) outside
  · intro _
    rw [pc, BitVec.add_assoc]
    exact atImage 491 (by decide)
  · intro i j
    rw [digestAddress, ctx, sp, BitVec.sub_sub, BitVec.add_assoc,
      show 328#64 + 8#64 = 336#64 from rfl, moveBase]
    exact (show ∀ i j : Fin 8, 8 ≤ (336#64 - 264#64 +
      (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)).toNat by decide +kernel) i j
  · intro i j k fit
    rw [digestAddress, ctx, buf, BitVec.add_assoc, BitVec.add_assoc (s.regs.get .rsp - 264#64),
      ← BitVec.sub_sub, BitVec.add_comm (s.regs.get .rsp - 264#64), BitVec.add_sub_cancel]
    exact (show ∀ i j : Fin 8, ∀ k : Fin 14, 8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      (72#64 + BitVec.ofNat 64 (8 * k.val))).toNat by decide +kernel) i j ⟨k, fit⟩

end Crypto.SHA512OneShot.X86_64
