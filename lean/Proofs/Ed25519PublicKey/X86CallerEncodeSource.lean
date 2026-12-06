import Proofs.Ed25519PublicKey.X86CallerEncodeDispatch
import Proofs.Ed25519PublicKey.X86BoundOperands

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (CodeAuthority move_effect move)
open Crypto.SHA512Block.X86_64 (seedCall)
open Crypto.HMACSHA256.X86_64 (direct_call store64_outside)
open Crypto.ARM64.Imported (address_delta)

private theorem encoderArgs_keeps (s : Cpu) (live : s.ms = none) :
    let out := run publicKeyEncodeArgs s
    out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.rip = s.rip + 8#64 ∧ out.ms = none := by
  let a := step (move .rdi .rbx) s
  have moved := move_effect s .rdi .rbx live
  have ready : a.ms = none := (congrArg Cpu.ms moved).trans live
  change let out := step ⟨.lea .q .rsi {base := some .rsp, disp := 64#64}, 5⟩ a
    out.mem = _ ∧ out.regs.get .rsp = _ ∧ out.rip = _ ∧ out.ms = _
  rw [step_lea .q .rsi _ ready rfl, show a = _ from moved]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc, live]

private theorem publicEncodeEntryShape (windows : Bool) (s : Cpu) :
    publicEncodeEntry windows s = step (seedCall publicEncodeDisplacement)
      (run publicKeyEncodeArgs (publicMultiplied windows s)) := rfl

set_option maxRecDepth 8192 in
private theorem encoderCallMemory {base : Val} {auth : Crypto.Baseline.Authority} {parent called : Cpu}
    (shape : called = step (seedCall publicEncodeDisplacement) (run publicKeyEncodeArgs parent))
    (priorPC : parent.rip = base + 53#64)
    (priorLive : parent.ms = none)
    (code : CodeAuthority encodeImage (base + 4688#64) auth) :
    called.mem = parent.mem.writeSize .q (parent.regs.get .rsp - 8#64) ((run publicKeyEncodeArgs parent).rip + 5#64) := by
  let args := run publicKeyEncodeArgs parent
  have view := encoderArgs_keeps parent priorLive
  have target : args.rip + 5#64 + publicEncodeDisplacement = base + 4688#64 := by
    rw [show args.rip = _ from view.2.2.1, priorPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canonicalTarget : canonical (args.rip + 5#64 + publicEncodeDisplacement) = true := by
    rw [target]
    simpa only [BitVec.add_zero] using (code.code 0 (by decide +kernel)).1
  rw [shape, show step (seedCall publicEncodeDisplacement) args = _ from
      direct_call args publicEncodeDisplacement view.2.2.2 canonicalTarget]
  change args.mem.writeSize .q (args.regs.get .rsp - 8#64) (args.rip + 5#64) = _
  rw [show args.mem = _ from view.1, show args.regs.get .rsp = _ from view.2.1]

set_option maxRecDepth 8192 in
private theorem encoderSourceFromState {base : Val} {auth : Crypto.Baseline.Authority} {root parent called : Cpu}
    (shape : called = step (seedCall publicEncodeDisplacement) (run publicKeyEncodeArgs parent))
    (source : called.regs.get .rsi = root.regs.get .rsp - 184#64)
    (priorPC : parent.rip = base + 53#64)
    (priorSP : parent.regs.get .rsp = root.regs.get .rsp - 248#64)
    (priorLive : parent.ms = none)
    (code : CodeAuthority encodeImage (base + 4688#64) auth) :
    encodingPoint called = pointAt parent (root.regs.get .rsp - 184#64) := by
  let args := run publicKeyEncodeArgs parent
  have physical := encoderCallMemory shape priorPC priorLive code
  have point : root.regs.get .rsp - 184#64 = parent.regs.get .rsp + 64#64 := by
    rw [priorSP]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact linkedPointInput called parent (args.rip + 5#64) (root.regs.get .rsp - 184#64)
    (source.trans point) physical point

set_option maxRecDepth 8192 in
theorem publicKeyEncoder_pointMemory {windows base auth s}
    (dispatch : CallerEncodeDispatch windows base auth s)
    (priorPC : (publicMultiplied windows s).rip = base + 53#64)
    (priorSP : (publicMultiplied windows s).regs.get .rsp = s.regs.get .rsp - 248#64)
    (priorLive : (publicMultiplied windows s).ms = none)
    (code : CodeAuthority encodeImage (base + 4688#64) auth) :
    encodingPoint (publicEncodeEntry windows s) = pointAt (publicMultiplied windows s) (s.regs.get .rsp - 184#64) :=
  encoderSourceFromState (publicEncodeEntryShape windows s) dispatch.source priorPC priorSP priorLive code

set_option maxRecDepth 8192 in
private theorem encoderCallOutside {base : Val} {auth : Crypto.Baseline.Authority} {parent called : Cpu}
    (shape : called = step (seedCall publicEncodeDisplacement) (run publicKeyEncodeArgs parent))
    (priorPC : parent.rip = base + 53#64) (priorLive : parent.ms = none)
    (code : CodeAuthority encodeImage (base + 4688#64) auth)
    (p : Val) (outside : 8 ≤ (p - (parent.regs.get .rsp - 8#64)).toNat) :
    called.mem.read p = parent.mem.read p := by
  rw [encoderCallMemory shape priorPC priorLive code]
  exact store64_outside _ _ _ _ outside

theorem publicKeyEncoder_callOutside {windows base auth s}
    (priorPC : (publicMultiplied windows s).rip = base + 53#64)
    (priorLive : (publicMultiplied windows s).ms = none)
    (code : CodeAuthority encodeImage (base + 4688#64) auth) (p : Val)
    (outside : 8 ≤ (p - ((publicMultiplied windows s).regs.get .rsp - 8#64)).toNat) :
    (publicEncodeEntry windows s).mem.read p = (publicMultiplied windows s).mem.read p :=
  encoderCallOutside (publicEncodeEntryShape windows s) priorPC priorLive code p outside

end Crypto.Ed25519.PublicKey.X86_64
