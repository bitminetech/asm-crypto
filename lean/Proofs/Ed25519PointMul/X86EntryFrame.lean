import Proofs.Ed25519PointMul.X86EntryReplay

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerStack move move_effect caller_enter_execution enteredCaller entered_caller_state)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X86_64 (byteView)
open Crypto.Ed25519.PublicKey.X86_64 (snapshotWords_keepsRegister snapshotWords_frame)

private theorem pointSaved_preserves (s : Cpu) (live : s.ms = none) (r : GPR) (safe : r ≠ .rsp) :
    (mulSaved s).regs.get r = s.regs.get r := by
  rw [show mulSaved s = enteredCaller s 392#64 7 from caller_enter_execution s 392#64 7 live]
  rw [(entered_caller_state s 392#64 7).2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm safe)]

theorem pointMul_savedMem (s : Cpu) (live : s.ms = none) :
    (mulSaved s).mem = pushedMemory s 6 := by
  rw [show mulSaved s = enteredCaller s 392#64 7 from caller_enter_execution s 392#64 7 live]
  exact (entered_caller_state s 392#64 7).2.2.2

private theorem pointPointers_shape (s : Cpu) (live : s.ms = none) :
    (run mulPointers s).regs = (s.regs.set .rbx (s.regs.get .rdx)).set .rbp (s.regs.get .rdi) ∧
      (run mulPointers s).mem = s.mem := by
  let first := step (move .rbx .rdx) s
  have a := move_effect s .rbx .rdx live
  have awake : first.ms = none := (congrArg Cpu.ms a).trans live
  have b := move_effect first .rbp .rdi awake
  change (step (move .rbp .rdi) first).regs = _ ∧ (step (move .rbp .rdi) first).mem = _
  rw [b, show first = _ from a, Regs.get_set_ne _ _ _ _ (by decide)]
  exact ⟨rfl, rfl⟩

private theorem pointIndex_keeps (s : Cpu) (live : s.ms = none) (r : GPR) (safe : r ≠ .r12) :
    (run mulIndexCode s).regs.get r = s.regs.get r := by
  change (step ⟨.mov .d (.reg .r12) (.imm 255#64), 6⟩ s).regs.get r = _
  rw [step_mov_reg_imm _ _ _ live, Regs.get_set_ne _ _ _ _ (Ne.symm safe)]

structure CallerPointEntryFrame (s : Cpu) : Prop where
  scalar : (mulEntered s).regs.get .rbp = s.regs.get .rdi
  target : (mulEntered s).regs.get .rbx = s.regs.get .rdx
  cell : ∀ p : Val, 384 ≤ (p - callerStack s 392#64).toNat →
    (byteView (mulEntered s).mem).cells p = (byteView (mulSaved s).mem).cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem callerPointEntry_frame (s : Cpu) (live : s.ms = none) : CallerPointEntryFrame s := by
  let ptr := mulPointerReady s
  let copied := mulBaseSaved s
  let neutral := mulNeutral s
  have saved := mulSavedControl s live
  have args := mulPointersControl (mulSaved s) saved.2.2.2.2
  have pointers := pointPointers_shape (mulSaved s) saved.2.2.2.2
  have argsLive : ptr.ms = none := args.2.2.2.2
  have copy (r : GPR) (safe : r ≠ .rax) := snapshotWords_keepsRegister ptr .rsi 256 argsLive r safe 16
  have copiedStack : copied.regs.get .rsp = callerStack s 392#64 :=
    (copy .rsp (by decide)).1.trans (args.2.1.trans saved.2.1)
  have content := neutralPrefix_effect copied 16 (copy .rsp (by decide)).2
  have neutralAlive : neutral.ms = none := content.2.2
  have index := mulIndex_effect neutral neutralAlive
  have fromBase (r : GPR) (a : r ≠ .rax) (b : r ≠ .r12) :
      (mulEntered s).regs.get r = ptr.regs.get r :=
    (pointIndex_keeps neutral neutralAlive r b).trans
      ((congrArg (fun regs : Regs => regs.get r) content.2.1).trans (copy r a).1)
  have scalar := (fromBase .rbp (by decide) (by decide)).trans
    (args.2.2.1.trans (pointSaved_preserves s live .rdi (by decide)))
  have tgt : ptr.regs.get .rbx = s.regs.get .rdx := by
    rw [show ptr.regs = _ from pointers.1, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same]
    exact pointSaved_preserves s live .rdx (by decide)
  refine ⟨scalar, (fromBase .rbx (by decide) (by decide)).trans tgt, ?_⟩
  intro p outside
  have copyStack : ptr.regs.get .rsp = callerStack s 392#64 := args.2.1.trans saved.2.1
  have dst : ∀ j < 16, 8 ≤ (p - (ptr.regs.get .rsp + BitVec.ofNat 64 (256 + 8 * j))).toNat := by
    intro j fit
    rw [copyStack, ← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 256 + 8 * j < 2^64)]
    have limit := (p - callerStack s 392#64).isLt
    have delta : 2^64 - (256 + 8 * j) + (p - callerStack s 392#64).toNat =
        ((p - callerStack s 392#64).toNat - (256 + 8 * j)) + 2^64 := by omega
    rw [delta, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have copiedCell : (byteView copied.mem).cells p = (byteView ptr.mem).cells p :=
    snapshotWords_frame ptr .rsi 256 16 argsLive p dst
  have neutralCell : (byteView neutral.mem).cells p = (byteView copied.mem).cells p := by
    rw [show byteView neutral.mem = _ from content.1, copiedStack]
    exact writeWords_outside _ _ _ 16 p (by omega)
  calc
    (byteView (mulEntered s).mem).cells p = (byteView neutral.mem).cells p :=
      congrArg (fun m => (byteView m).cells p) index.1
    _ = (byteView copied.mem).cells p := neutralCell
    _ = (byteView ptr.mem).cells p := copiedCell
    _ = (byteView (mulSaved s).mem).cells p := congrArg (fun m => (byteView m).cells p) pointers.2

end Crypto.Ed25519.PointMul.X86_64
