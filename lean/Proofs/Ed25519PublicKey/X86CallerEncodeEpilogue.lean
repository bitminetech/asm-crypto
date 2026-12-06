import Proofs.Ed25519PublicKey.X86CallerEncodeBody
import Proofs.Ed25519PublicKey.X86CallerEncodeFinish
import Proofs.Ed25519PublicKey.X86CallerPowerABI

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack caller_enter_execution entered_caller_state)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_memory return_run restored_live restored_register restored_stack_and_link)
open Crypto.X86_64 (byteView savedReg)
open Crypto.ARM64.Imported (address_delta)

def EncoderOutputSeparation (s : Cpu) : Prop :=
  ∀ j < 56 + 40, 32 ≤ (callerStack s 104#64 + BitVec.ofNat 64 (64 + j) - s.regs.get .rdi).toNat

private theorem bodyKeptByte {windows root auth s} (body : CallerEncoderBody windows root auth s)
    (j : Nat) (lo : 312 ≤ j) (hi : j < 368) :
    (encodeFrozenY (imageBase windows root .pointEncode) s).mem.read
      (encodeLocalFloor (encodeSaved s) + BitVec.ofNat 64 j) =
        (encodeSaved s).mem.read (encodeLocalFloor (encodeSaved s) + BitVec.ofNat 64 j) := by
  let base := imageBase windows root .pointEncode
  let a := encodeSaved s
  let p := encodePowered base s
  let x := encodeX base s
  let y := encodeY base s
  let cx := encodeFrozenX base s
  let cy := encodeFrozenY base s
  have qp : encodeLocalFloor p = encodeLocalFloor a := congrArg (· - 208#64) body.power.native.stack
  have qx : encodeLocalFloor x = encodeLocalFloor a := (congrArg (· - 208#64) body.affineX.native.stack).trans qp
  have qy : encodeLocalFloor y = encodeLocalFloor a := (congrArg (· - 208#64) body.affineY.native.stack).trans qx
  have qc : encodeLocalFloor cx = encodeLocalFloor a := (congrArg (· - 208#64) body.freezeX.native.stack).trans qy
  have pow := encoderPower_keepsByte body.power body.start.live j (by omega) (by omega)
  have ax := encoderAffine_keepsByte body.affineX body.power.native.live j (by omega) (by omega)
    (Or.inr (by change 240 + 32 ≤ j; omega))
  have ay := encoderAffine_keepsByte body.affineY body.affineX.native.live j (by omega) (by omega)
    (Or.inr (by change 272 + 32 ≤ j; omega))
  have fx := encoderFreeze_keepsByte body.freezeX body.affineY.native.live j (by omega) (by omega)
    (Or.inr (by change 240 + 32 ≤ j; omega))
  have fy := encoderFreeze_keepsByte body.freezeY body.freezeX.native.live j (by omega) (by omega)
    (Or.inr (by change 272 + 32 ≤ j; omega))
  rw [qp] at ax
  rw [qx] at ay
  rw [qy] at fx
  rw [qc] at fy
  exact fy.trans (fx.trans (ay.trans (ax.trans pow)))

private def encoderOutputAuthority (auth : Authority) (s : Cpu) : Authority :=
  { auth with writable := fun p => auth.writable p ∧ (p - s.regs.get .rbx).toNat < 32 }

private theorem narrowOutputMemory {base auth s} (m : EncodeOutputMemory base auth s) :
    EncodeOutputMemory base (encoderOutputAuthority auth s) s := by
  refine ⟨m.text, ⟨m.code.code, fun p x w => m.code.separate p x w.1⟩, m.pc, m.live, m.input, ?_⟩
  intro j fit
  have allow := m.output j fit
  refine ⟨allow.1, allow.2, ?_⟩
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact fit

private theorem encoderOutput_keeps {windows root auth s}
    (m : EncodeOutputMemory (imageBase windows root .pointEncode) auth s)
    (p : Val) (away : 32 ≤ (p - s.regs.get .rbx).toNat) :
    (run encodeFinishCode s).mem.read p = s.mem.read p := by
  have admissible := callerEncoderOutput_fromMemory (narrowOutputMemory m)
  have path : LinkedPath windows root (encoderOutputAuthority auth s) s (run encodeFinishCode s) :=
    LinkedPath.fromScalar (routine := .pointEncode) (fun _ => rfl) (MachineSeedPath.fragment admissible)
  obtain ⟨_, replay⟩ := path
  exact replay.keepsReadOnly p (fun w => Nat.not_lt_of_ge away w.2)

private theorem encoder_copySeparation (s : Cpu) (live : s.ms = none)
    (gap : ∀ j < 32, 32 ≤ (s.regs.get .rsp + 64#64 + BitVec.ofNat 64 j - s.regs.get .rbx).toNat) :
    EncodeFinishAccess s := by
  let signed := signStored s
  have effect := signStored_effect s live
  refine ⟨live, ?_, ?_⟩
  · intro i j
    rw [stackCopySource, stackCopyTarget, show signed.regs.get .rsp = _ from effect.stack,
      show signed.regs.get .rbx = _ from effect.target, BitVec.add_assoc (s.regs.get .rsp + 64#64), ← BitVec.ofNat_add]
    exact le_trans (show 8 * i.val ≤ 32 by have := i.isLt; omega) (gap (8 * i.val + j.val)
      (by have := i.isLt; have := j.isLt; omega))
  · intro i j
    rw [BitVec.add_assoc (s.regs.get .rsp + 64#64), ← BitVec.ofNat_add, ← BitVec.sub_sub]
    have distance := gap (8 * i.val + j.val) (by have := i.isLt; have := j.isLt; omega)
    let p := s.regs.get .rsp + 64#64 + BitVec.ofNat 64 (8 * i.val + j.val) - s.regs.get .rbx
    change 8 ≤ (p - 24#64).toNat
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have bound := p.isLt
    have eq : 2 ^ 64 - 24 % 2 ^ 64 + p.toNat = (p.toNat - 24) + 2 ^ 64 := by
      change 32 ≤ p.toNat at distance
      omega
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    change 32 ≤ p.toNat at distance
    omega

theorem encoderFinish_cursor (s : Cpu) (live : s.ms = none) :
    let out := run encodeFinishCode s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.rip = s.rip + 47#64 ∧ out.ms = none := by
  let afterSign := signStored s
  have sig := signStored_effect s live
  let first := run (stackCopyWord 64 0) afterSign
  let second := run (stackCopyWord 64 1) first
  have a := stackCopyWord_effect afterSign 64 0 sig.live
  have b := stackCopyWord_effect first 64 1 a.live
  have c := stackCopyWord_effect second 64 2 b.live
  refine ⟨c.stack.trans (b.stack.trans (a.stack.trans sig.stack)), ?_, c.live⟩
  have ripStep (u : Cpu) (i : Nat) (h : u.ms = none) :
      (run (stackCopyWord 64 i) u).rip = u.rip + 5#64 +
        BitVec.ofNat 64 (stackCopyWrite (8 * i)).len := by
    let k := step (stackCopyRead (64 + 8 * i)) u
    have read := stackCopyRead_effect u (64 + 8 * i) h
    have ok : k.ms = none := (congrArg Cpu.ms read).trans h
    have write := stackCopyWrite_effect k (8 * i) ok
    change (step (stackCopyWrite (8 * i)) k).rip = _
    rw [write, show k.rip = _ from congrArg Cpu.rip read]
    simp only [stackCopyRead, if_neg (show ¬64 + 8 * i = 0 by omega)]
  change (run (stackCopyWord 64 2) second).rip = _
  rw [ripStep second 2 b.live, show second.rip = _ from ripStep first 1 a.live,
    show first.rip = _ from ripStep afterSign 0 sig.live]
  rw [show afterSign.rip = _ from signStored_pc s live]
  simp only [stackCopyWrite, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem encoderTailSavedCells {windows root auth s}
    (body : CallerEncoderBody windows root auth s)
    (output : EncodeOutputMemory (imageBase windows root .pointEncode) auth
      (encodeFrozenY (imageBase windows root .pointEncode) s))
    (separate : EncoderOutputSeparation s) :
    ∀ i : Fin 56,
      let p := savedBase s + BitVec.ofNat 64 i.val
      (encodeStored (imageBase windows root .pointEncode) s).mem.read p = (encodeSaved s).mem.read p := by
  intro i
  let p := savedBase s + BitVec.ofNat 64 i.val
  have atStack : p = callerStack s 104#64 + BitVec.ofNat 64 (104 + i.val) := by
    dsimp only [p]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, callerStack, BitVec.sub_add_cancel]
    rfl
  have atFloor : p = encodeLocalFloor (encodeSaved s) + BitVec.ofNat 64 (312 + i.val) := by
    rw [atStack, encodeLocalFloor, body.start.stack]
    have offset : BitVec.ofNat 64 (312 + i.val) = 208#64 + BitVec.ofNat 64 (104 + i.val) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [offset, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have far : 32 ≤ (p - (encodeFrozenY (imageBase windows root .pointEncode) s).regs.get .rbx).toNat := by
    rw [body.output, atStack]
    have bound := separate (40 + i.val) (by have := i.isLt; omega)
    have index : 64 + (40 + i.val) = 104 + i.val := by omega
    change 32 ≤ (callerStack s 104#64 + BitVec.ofNat 64 (64 + (40 + i.val)) - s.regs.get .rdi).toNat at bound
    rw [index] at bound
    exact bound
  have prev := bodyKeptByte body (312 + i.val) (by omega) (by have := i.isLt; omega)
  rw [← atFloor] at prev
  exact (encoderOutput_keeps output p far).trans prev

set_option maxRecDepth 8192 in
private theorem encoderSavedMem {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s) :
    (encodeSaved s).mem = (powerSaved s).mem := by
  rw [show encodeSaved s = _ from caller_enter_execution s 104#64 4 memory.active,
    show powerSaved s = _ from caller_enter_execution s 72#64 4 memory.active,
    (entered_caller_state s 104#64 4).2.2.2, (entered_caller_state s 72#64 4).2.2.2]

structure CallerEncoderTail (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  write : EncodeAccess (imageBase windows root .pointEncode) auth (encodeFrozenY (imageBase windows root .pointEncode) s) encodeFinishCode
  ret : EncodeAccess (imageBase windows root .pointEncode) auth (encodeStored (imageBase windows root .pointEncode) s) encodeRestore
  path : LinkedPath windows root auth (encodeFrozenY (imageBase windows root .pointEncode) s)
    (encodeReturned (imageBase windows root .pointEncode) s)
  copy : EncodeFinishAccess (encodeFrozenY (imageBase windows root .pointEncode) s)
  storedLive : (encodeStored (imageBase windows root .pointEncode) s).ms = none
  returnTarget : canonical ((encodeStored (imageBase windows root .pointEncode) s).mem.readSize .q
    ((encodeStored (imageBase windows root .pointEncode) s).regs.get .rsp + 104#64 + 48#64)) = true
  pc : (encodeReturned (imageBase windows root .pointEncode) s).rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : (encodeReturned (imageBase windows root .pointEncode) s).regs.get .rsp = s.regs.get .rsp + 8#64
  regs : ∀ i : Fin 6, (encodeReturned (imageBase windows root .pointEncode) s).regs.get (savedReg i) = s.regs.get (savedReg i)
  live : (encodeReturned (imageBase windows root .pointEncode) s).ms = none

set_option maxRecDepth 8192 in
private theorem encoderRestoreABI (s out : Cpu) (callerLive : s.ms = none) (active : out.ms = none)
    (stack : out.regs.get .rsp = callerStack s 104#64) (frame : PowerSavedCells s out)
    (canReturn : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    canonical (out.mem.readSize .q (out.regs.get .rsp + 104#64 + 48#64)) = true ∧
    (run encodeRestore out).rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    (run encodeRestore out).regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, (run encodeRestore out).regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    (run encodeRestore out).ms = none := by
  have slot : out.regs.get .rsp + 104#64 = savedBase s := by
    rw [stack, callerStack, BitVec.sub_add_cancel]
    rfl
  have entryLink : savedBase s + 48#64 = s.regs.get .rsp := by rw [savedBase, BitVec.sub_add_cancel]
  have saved := powerSavedWord frame 48 (by decide)
  change out.mem.readSize .q (savedBase s + 48#64) =
    (powerSaved s).mem.readSize .q (savedBase s + 48#64) at saved
  have returnWord : out.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [entryLink] at saved
    exact saved.trans (powerSavedLink s callerLive)
  have ret : canonical (out.mem.readSize .q (out.regs.get .rsp + 104#64 + 48#64)) = true := by
    rw [slot, entryLink, returnWord]
    exact canReturn
  have done := return_run out 104#64 4 active ret
  have pc : (run encodeRestore out).rip = s.mem.readSize .q (s.regs.get .rsp) := by
    unfold encodeRestore
    rw [done, (restored_stack_and_link _ _ _).2.1, slot, entryLink, returnWord]
  have rsp : (run encodeRestore out).regs.get .rsp = s.regs.get .rsp + 8#64 := by
    unfold encodeRestore
    rw [done, (restored_stack_and_link _ _ _).1, slot, show 56#64 = 48#64 + 8#64 from rfl,
      ← BitVec.add_assoc, entryLink]
  have regs (i : Fin 6) : (run encodeRestore out).regs.get (savedReg i) = s.regs.get (savedReg i) := by
    unfold encodeRestore
    rw [done, restored_register, slot]
    have word := powerSavedWord frame (savedOffset i) (by unfold savedOffset; have := i.isLt; omega)
    exact word.trans (by rw [powerSavedMem s callerLive]; exact Crypto.HMACSHA256.X86_64.frame_saved_word .entry s i)
  exact ⟨ret, pc, rsp, regs, (congrArg Cpu.ms done).trans ((restored_live out 104#64 4).trans active)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem callerEncoder_tail {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s) (body : CallerEncoderBody windows root auth s)
    (out : FieldWriteBytes auth (s.regs.get .rdi) 32) (apart : EncoderOutputSeparation s)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) : CallerEncoderTail windows root auth s := by
  let base := imageBase windows root .pointEncode
  let state := encodeFrozenY base s
  let stored := encodeStored base s
  have sp : state.regs.get .rsp = callerStack s 104#64 := body.stack.trans body.start.stack
  have initial : state.ms = none := body.freezeY.native.live
  have code := memory.images.follow body.path
  have w := body.start.bounds.follow body.stack
  have read : FieldReadBytes auth (state.regs.get .rsp) 96 := by
    have recombine : state.regs.get .rsp = encodeLocalFloor state + 208#64 := (BitVec.sub_add_cancel _ _).symm
    rw [recombine]
    exact encoderRead w 208 96 (by decide)
  have resources : EncodeOutputMemory base auth state :=
    ⟨code.head, code.code, body.freezeY.native.pc, initial, read, body.output.symm ▸ out⟩
  have use := callerEncoderOutput_fromMemory resources
  have after : LinkedPath windows root auth state stored :=
    LinkedPath.fromScalar (routine := .pointEncode) (fun _ => rfl) (MachineSeedPath.fragment use)
  have cursor := encoderFinish_cursor state initial
  have afterPC : stored.rip = base + 149#64 := by
    rw [show stored.rip = _ from cursor.2.1, resources.pc, BitVec.add_assoc]
    rfl
  have adjust : stored.regs.get .rsp = callerStack s 104#64 := cursor.1.trans sp
  have cells : PowerSavedCells s stored := by
    intro i
    have value := encoderTailSavedCells body resources apart i
    rw [← encoderSavedMem memory]
    exact congrArg (fun b : BitVec 8 => some (none, b)) value
  have regs := encoderRestoreABI s stored memory.active cursor.2.2 adjust cells link
  have retAt : stored.regs.get .rsp + 104#64 = encodeLocalFloor state + 312#64 := by
    rw [show stored.regs.get .rsp = _ from cursor.1, encodeLocalFloor]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have restoreRead : FieldReadBytes auth (stored.regs.get .rsp + 104#64) 56 := by
    rw [retAt]
    exact encoderRead w 312 56 (by decide)
  have later := code.follow after
  have finish := callerEncoderRestore_fromMemory ⟨later.head, later.code, afterPC, cursor.2.2, regs.1, restoreRead⟩
  have head : LinkedPath windows root auth stored (encodeReturned base s) :=
    LinkedPath.fromScalar (routine := .pointEncode) (fun _ => rfl) (MachineSeedPath.fragment finish)
  have gap : ∀ j < 32, 32 ≤ (state.regs.get .rsp + 64#64 + BitVec.ofNat 64 j - state.regs.get .rbx).toNat := by
    intro j fit
    rw [show state.regs.get .rsp = _ from sp, show state.regs.get .rbx = _ from body.output,
      BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact apart j (by omega)
  exact ⟨use, finish, after.trans head, encoder_copySeparation state initial gap, cursor.2.2, regs.1,
    regs.2.1, regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2⟩

end Crypto.Ed25519.PublicKey.X86_64
