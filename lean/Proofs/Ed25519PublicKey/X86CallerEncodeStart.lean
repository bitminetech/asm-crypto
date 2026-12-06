import Proofs.Ed25519PublicKey.X86CallerEncodeLeaves

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open Crypto.ARM64.Imported (address_delta)

structure CallerEncoderStartMemory (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  images : EncoderNativeImages windows root auth s
  entry : s.rip = imageBase windows root .pointEncode
  active : s.ms = none
  point : s.regs.get .rsi = s.regs.get .rsp + 72#64
  read : FieldReadBytes auth (callerStack s 104#64 - 208#64) 560
  write : FieldWriteBytes auth (callerStack s 104#64 - 208#64) 360

structure CallerEncoderStart (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  save : EncodeAccess (imageBase windows root .pointEncode) auth s encodeSave
  path : LinkedPath windows root auth s (encodeSaved s)
  image : EncoderNativeImages windows root auth (encodeSaved s)
  bounds : EncoderLocalWindows auth (encodeSaved s)
  pc : (encodeSaved s).rip = imageBase windows root .pointEncode + 14#64
  live : (encodeSaved s).ms = none
  stack : (encodeSaved s).regs.get .rsp = callerStack s 104#64
  dest : (encodeSaved s).regs.get .rdi = s.regs.get .rdi
  source : (encodeSaved s).regs.get .rsi = s.regs.get .rsi
  point : (encodeSaved s).regs.get .rsi = (encodeSaved s).regs.get .rsp + 224#64

private theorem encoderSaveGrants {auth s} (w : FieldWriteBytes auth (callerStack s 104#64 - 208#64) 360) :
    FieldWriteBytes auth (callerStack s 104#64) 152 := by
  intro j bound
  have atFloor : callerStack s 104#64 = (callerStack s 104#64 - 208#64) + BitVec.ofNat 64 208 :=
    (BitVec.sub_add_cancel _ _).symm
  rw [atFloor, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact w (208 + j) (by omega)

set_option maxRecDepth 8192 in
theorem callerEncoderStart_fromMemory {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s) : CallerEncoderStart windows root auth s := by
  let saved := encodeSaved s
  let base := imageBase windows root .pointEncode
  have flashed := caller_enter_execution s 104#64 4 memory.active
  have out := entered_caller_state s 104#64 4
  have live : saved.ms = none := by
    rw [show saved = _ from flashed]
    exact out.1.trans memory.active
  have pc : saved.rip = base + 14#64 := by
    rw [show saved = _ from flashed, out.2.1, memory.entry]
    rfl
  have rsp : saved.regs.get .rsp = callerStack s 104#64 := by
    rw [show saved = _ from flashed, out.2.2.1, Regs.get_set_same]
  have regs (r : GPR) (off : r ≠ .rsp) : saved.regs.get r = s.regs.get r := by
    rw [show saved = _ from flashed, out.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm off)]
  have point : saved.regs.get .rsi = saved.regs.get .rsp + 224#64 := by
    rw [regs .rsi (by decide), rsp, memory.point, callerStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have save := encodeEntry_fromMemory ⟨memory.entry, memory.active, memory.images.head, memory.images.code,
    encoderSaveGrants memory.write⟩
  have path : LinkedPath windows root auth s saved :=
    LinkedPath.fromScalar (routine := .pointEncode) (fun _ => rfl) (MachineSeedPath.fragment save)
  have floor : encodeLocalFloor saved = callerStack s 104#64 - 208#64 := congrArg (· - 208#64) rsp
  have bounds : EncoderLocalWindows auth saved := ⟨floor.symm ▸ memory.read, floor.symm ▸ memory.write⟩
  exact ⟨save, path, memory.images.follow path, bounds, pc, live, rsp, regs .rdi (by decide), regs .rsi (by decide), point⟩

theorem encoderSaved_keepsInputByte {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s) (j : Nat) (fit : j < 128) :
    (encodeSaved s).mem.read (s.regs.get .rsi + BitVec.ofNat 64 j) =
      s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 j) := by
  have shape := caller_enter_execution s 104#64 4 memory.active
  have content := (entered_caller_state s 104#64 4).2.2.2
  have bytes : (encodeSaved s).mem = (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem := by
    rw [show encodeSaved s = _ from shape, content, frame_saved_memory]
  have ptr : s.regs.get .rsi = savedBase s + 120#64 := by
    rw [memory.point, savedBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have gap : 48 ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - savedBase s).toNat := by
    rw [ptr, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 120 = 120#64 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [bytes]
  exact frame_saved_outside .entry s _ gap

end Crypto.Ed25519.PublicKey.X86_64
