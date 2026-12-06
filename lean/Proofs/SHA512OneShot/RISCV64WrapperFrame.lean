import Proofs.SHA512OneShot.RISCV64WrapperFinal
import Proofs.SHA512OneShot.RISCV64UpdateFrame

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (caller_enter_execution caller_enter_saved savedBase)
open Crypto.SHA512Block.RISCV64 (SeedInitInput seedInitCall_result seedWrapperEntered seedWrapperInitEntry
  seedWrapperInitReturn seedWrapperUpdateEntry seedWrapperInit_effect seedWrapperUpdate_effect seedWrapperFinal_effect
  seedFinalizeEntered seedBuffer outsideFrame wordOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)

def wrapperFinalOut (s : CPU) (message : ByteList) :=
  runFinalize (wrapperFinalEntry s message) (message.bytes.size % 128)

structure WrapperBodyOutside (s : CPU) (message : ByteList) (p : Addr) : Prop where
  init : 72 ≤ (p - (seedWrapperInitEntry s).reg 10#5).toNat
  update : OutsideUpdate (seedWrapperUpdateEntry s) message p
  finalSaved : 104 ≤ (p - savedBase (wrapperFinalEntry s message)).toNat
  finalFirst : 112 ≤ message.bytes.size % 128 →
    outsideFrame (padExtraEntry (padBlock (seedFinalizeEntered (wrapperFinalEntry s message)) (message.bytes.size % 128))) p
  finalLast : outsideFrame (digestCall (finalLengthEntry (seedFinalizeEntered (wrapperFinalEntry s message))
    (message.bytes.size % 128))) p
  finalBuffer : 128 ≤ (p - seedBuffer (seedFinalizeEntered (wrapperFinalEntry s message))).toNat
  finalHash : 64 ≤ (p - (seedFinalizeEntered (wrapperFinalEntry s message)).reg 10#5).toNat
  finalOutput : 64 ≤ (p - (seedFinalizeEntered (wrapperFinalEntry s message)).reg 11#5).toNat

attribute [local irreducible] runFinalize wrapperFinalEntry seedWrapperEntered seedWrapperInitEntry
  seedWrapperUpdateEntry seedWrapperInitReturn

private theorem chainBodyMemory (first init returnInit update returnUpdate final returnFinal : CPU)
    (p : Addr) (firstArgs : init.mem = first.mem)
    (initial : returnInit.mem.cells p = init.mem.cells p)
    (updateArgs : update.mem = returnInit.mem)
    (updated : returnUpdate.mem.cells p = update.mem.cells p)
    (finalArgs : final.mem = returnUpdate.mem)
    (finalized : returnFinal.mem.cells p = final.mem.cells p) :
    returnFinal.mem.cells p = first.mem.cells p :=
  finalized.trans ((congrArg (fun m => m.cells p) finalArgs).trans (updated.trans
    ((congrArg (fun m => m.cells p) updateArgs).trans (initial.trans
      (congrArg (fun m => m.cells p) firstArgs)))))

private theorem finalizeTailFrame (s : CPU) (count : BitVec 64) (tail : Nat)
    (h : count.toNat % 128 = tail) (p : Addr)
    (frame : FinalizeFrameAt s (runFinalize s (count.toNat % 128)) p) :
    (runFinalize s tail).mem.cells p = s.mem.cells p :=
  (congrArg (fun n => (runFinalize s n).mem.cells p) h.symm).trans frame.cell

private theorem wrapperFinalOut_eq (s : CPU) (message : ByteList) :
    wrapperFinalOut s message = runFinalize (wrapperFinalEntry s message) (message.bytes.size % 128) := rfl

private theorem wrapperUpdateOut_eq (s : CPU) (message : ByteList) :
    wrapperUpdateOut s message = messageUpdate (seedWrapperUpdateEntry s) message := rfl

attribute [local irreducible] wrapperFinalOut wrapperUpdateOut

set_option maxRecDepth 8192 in
private theorem callerFinalFrame (s : CPU) (message : ByteList)
    (fits : message.bytes.size < 2^64)
    (final : FinalBodyInput (seedFinalizeEntered (wrapperFinalEntry s message))
      (BitVec.ofNat 64 message.bytes.size) (firstPadBlock message.bytes.data) (lastPadBlock message.bytes.data))
    (p : Addr) (apart : WrapperBodyOutside s message p) :
    (wrapperFinalOut s message).mem.cells p = (wrapperFinalEntry s message).mem.cells p := by
  let count := BitVec.ofNat 64 message.bytes.size
  let tail := message.bytes.size % 128
  have tailLen : count.toNat % 128 = tail :=
    congrArg (· % 128) ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt fits))
  have finalized := runFinalize_outside (wrapperFinalEntry s message) count (firstPadBlock message.bytes.data)
    (lastPadBlock message.bytes.data) final p apart.finalSaved
    (by rw [tailLen]; exact apart.finalFirst) (by rw [tailLen]; exact apart.finalLast)
    apart.finalBuffer apart.finalHash apart.finalOutput
  rw [wrapperFinalOut_eq]
  exact finalizeTailFrame (wrapperFinalEntry s message) count tail tailLen p finalized

private theorem wrapperFinalArgsMemory (s : CPU) (message : ByteList) :
    (wrapperFinalEntry s message).mem = (wrapperUpdateOut s message).mem := by
  unfold wrapperFinalEntry
  exact (seedWrapperFinal_effect (wrapperUpdateOut s message)).1.mem

private theorem wrapperUpdateArgsMemory (s : CPU) :
    (seedWrapperUpdateEntry s).mem = (seedWrapperInitReturn s).mem := by
  unfold seedWrapperUpdateEntry
  exact (seedWrapperUpdate_effect (seedWrapperInitReturn s)).1.mem

private theorem wrapperInitArgsMemory (s : CPU) :
    (seedWrapperInitEntry s).mem = (seedWrapperEntered s).mem := by
  unfold seedWrapperInitEntry
  exact (seedWrapperInit_effect (seedWrapperEntered s)).1.mem

private theorem wrapperInitFrame (s : CPU) (init : SeedInitInput (seedWrapperInitEntry s)) (p : Addr)
    (outside : 72 ≤ (p - (seedWrapperInitEntry s).reg 10#5).toNat) :
    (seedWrapperInitReturn s).mem.cells p = (seedWrapperInitEntry s).mem.cells p := by
  unfold seedWrapperInitReturn
  exact (seedInitCall_result _ init).outside p outside

private theorem wrapperUpdateFrame (s : CPU) (message : ByteList)
    (update : UpdateReferenceInput (seedWrapperUpdateEntry s) message) (p : Addr)
    (outside : OutsideUpdate (seedWrapperUpdateEntry s) message p) :
    (wrapperUpdateOut s message).mem.cells p = (seedWrapperUpdateEntry s).mem.cells p := by
  rw [wrapperUpdateOut_eq]
  exact messageUpdate_outside (seedWrapperUpdateEntry s) message update p outside

set_option maxRecDepth 8192 in
theorem wrapperBody_outside (s : CPU) (message : ByteList)
    (init : SeedInitInput (seedWrapperInitEntry s)) (update : UpdateReferenceInput (seedWrapperUpdateEntry s) message)
    (final : FinalBodyInput (seedFinalizeEntered (wrapperFinalEntry s message))
      (BitVec.ofNat 64 message.bytes.size) (firstPadBlock message.bytes.data) (lastPadBlock message.bytes.data))
    (p : Addr) (apart : WrapperBodyOutside s message p) :
    (wrapperFinalOut s message).mem.cells p = (seedWrapperEntered s).mem.cells p :=
  chainBodyMemory (seedWrapperEntered s) (seedWrapperInitEntry s) (seedWrapperInitReturn s) (seedWrapperUpdateEntry s)
    (wrapperUpdateOut s message) (wrapperFinalEntry s message) (wrapperFinalOut s message) p
    (wrapperInitArgsMemory s) (wrapperInitFrame s init p apart.init)
    (wrapperUpdateArgsMemory s) (wrapperUpdateFrame s message update p apart.update)
    (wrapperFinalArgsMemory s message) (callerFinalFrame s message update.lengthFit final p apart)

set_option maxRecDepth 8192 in
theorem wrapperBody_saved (s : CPU) (message : ByteList)
    (init : SeedInitInput (seedWrapperInitEntry s)) (update : UpdateReferenceInput (seedWrapperUpdateEntry s) message)
    (final : FinalBodyInput (seedFinalizeEntered (wrapperFinalEntry s message))
      (BitVec.ofNat 64 message.bytes.size) (firstPadBlock message.bytes.data) (lastPadBlock message.bytes.data))
    (slots : ∀ i : Fin 13, ∀ j : Fin 8, WrapperBodyOutside s message (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val))
    (i : Fin 13) :
    (wrapperFinalOut s message).mem.read64 (savedBase s + wordOffset i.val) =
      s.reg (frameSlot i.val).register := by
  have own : (seedWrapperEntered s).mem.read64 (savedBase s + wordOffset i.val) =
      s.reg (frameSlot i.val).register := by unfold seedWrapperEntered; exact caller_enter_saved s 208 i
  refine Eq.trans (read64_eq_of_cells _ ?_) own
  intro j
  exact wrapperBody_outside s message init update final _ (slots i j)

end Crypto.SHA512OneShot.RISCV64
