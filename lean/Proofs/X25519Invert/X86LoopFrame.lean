import Proofs.X25519Invert.X86Value

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.Standard.X86_64 (writes_byteView)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

abbrev OutsideLoop := OutsideBody

attribute [local irreducible] runRound afterSquare CallSite.product

theorem RoundExit.keeps_cell {base : Val} {a : Authority} {s : Cpu} {i : Fin 255}
    (checked : RoundExit base a s i) (p : Val) (outside : OutsideLoop (s.regs.get .rsp) p) :
    (byteView (runRound s i).mem).cells p = (byteView s.mem).cells p := by
  have squared := CallSite.square.product_frame s checked.squareArgs checked.squareSerial p outside
  have tabled : (byteView (afterSquare s).mem).cells p = (byteView s.mem).cells p := by
    rw [checked.tableMemory]
    exact squared
  have sp : (afterSquare s).regs.get .rsp = s.regs.get .rsp :=
    checked.tableStack.trans (product_stack checked.squareArgs checked.squareSerial)
  have held : OutsideLoop ((afterSquare s).regs.get .rsp) p := by rwa [sp]
  rw [checked.latchMemory]
  cases bit : exponent.testBit i.val
  · simp only [afterProducts, bit, Bool.false_eq_true, if_false]
    rw [(retain_effect (afterSquare s) checked.tableLive).memory, writes_byteView]
    exact (writeWords_outside _ _ _ _ _ held.2.2.2).trans tabled
  · obtain ⟨args, serial, _⟩ := checked.optionalProduct bit
    simp only [afterProducts, bit, if_true]
    rw [(skip_copy_frame (CallSite.multiply.product (afterSquare s)) serial.live).1]
    exact (CallSite.multiply.product_frame (afterSquare s) args serial p held).trans tabled

theorem loop_keeps_cell {base : Val} {a : Authority} (s : Cpu) (n : Nat) (fits : n < 255)
    (pc : s.rip = base + 0x3e#64) (index : s.regs.get .r12 = BitVec.ofNat 64 n) (live : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (tr : TableRights base a) (grants : StackGrants a s)
    (p : Val) (outside : OutsideLoop (s.regs.get .rsp) p) :
    (byteView (runLoop n fits s).mem).cells p = (byteView s.mem).cells p := by
  induction n generalizing s with
  | zero => exact (round_replay s ⟨0, fits⟩ pc index live code rights tr grants).keeps_cell p outside
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have round := round_replay s i pc index live code rights tr grants
    have counter : (runRound s i).regs.get .r12 = BitVec.ofNat 64 n := by
      rw [round.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have path := round.path
    have inside : OutsideLoop ((runRound s i).regs.get .rsp) p := by rwa [round.stack]
    exact (ih _ (by omega) (by simpa [i] using round.pc) counter round.live
      (path.keeps_images code rights tr) (grants.transport round.stack round.source) inside).trans
      (round.keeps_cell p outside)

theorem loop_status {base : Val} {a : Authority} (s : Cpu) (n : Nat) (fits : n < 255)
    (pc : s.rip = base + 0x3e#64) (index : s.regs.get .r12 = BitVec.ofNat 64 n) (live : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (tr : TableRights base a) (grants : StackGrants a s) :
    (runLoop n fits s).regs.get .rax = 0 := by
  induction n generalizing s with
  | zero =>
    let i : Fin 255 := ⟨0, fits⟩
    have round := round_replay s i pc index live code rights tr grants
    have bit : exponent.testBit i.val = true := by change exponent.testBit 0 = true; decide +kernel
    obtain ⟨_, serial, _⟩ := round.optionalProduct bit
    have held := congrArg (fun regs : Regs => regs.get .rax)
      (skip_copy_frame (CallSite.multiply.product (afterSquare s)) serial.live).2
    change (runRound s i).regs.get .rax = 0
    rw [round.latchStatus]
    simp only [afterProducts, bit, if_true]
    exact held.trans serial.success
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have round := round_replay s i pc index live code rights tr grants
    have counter : (runRound s i).regs.get .r12 = BitVec.ofNat 64 n := by
      rw [round.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    exact ih _ (by omega) (by simpa [i] using round.pc) counter round.live
      (round.path.keeps_images code rights tr) (grants.transport round.stack round.source)

end Crypto.X25519.Invert.X86_64
