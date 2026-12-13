import Proofs.BlsPsi.X86ADXCoordinateArgs
import Proofs.BlsPsi.X86ADXRealCopyAdmission

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Neg (resultAddr inputAddr)
open Crypto.BlsFpNeg.X86_64 (stackAddr)

def negateCPU (base : Val) (y : Bool) (s : Cpu) :=
  (negSite y).enter base (execute (negateSetup y) s)

def negateTrace (y : Bool) (s : Cpu) : List Event :=
  localTrace (negateSetup y) s ++
    [(s.rip+(if y then 16#64 else 13#64),(negSite y).call,[⟨true,s.regs.get .rsp-8#64,8⟩])]

structure NegPlaced {base : Val} (c : Invocation base) (y : Bool) (s : Cpu) : Prop where
  pc : s.rip = Child.negX.base base
  live : s.ms = none
  loaded : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s
  source : (⟨inputAddr s,48⟩ : Region) = workImag c.cpu y
  target : (⟨resultAddr s,48⟩ : Region) = imagTemporary c.cpu
  link : (⟨stackAddr s,8⟩ : Region) = callSlot c.cpu
  returnAddress : s.mem.readSize .q (stackAddr s) = (negSite y).resume base

theorem negate_dispatch {base : Val} {c : Invocation base} {s : Cpu} (y : Bool)
    (pc : s.rip = base+BitVec.ofNat 64 (negateSite y)) (live : s.ms = none)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64)
    (listed : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s) :
    LinkedReplay (wrapper base) c.authority s (negateTrace y s) (negateCPU base y s) ∧
      NegPlaced c y (negateCPU base y s) := by
  let prepared := execute (negateSetup y) s
  have shape := negate_setup y s live
  have nextPC : prepared.rip = s.rip+(if y then 16#64 else 13#64) := congrArg Cpu.rip shape
  have atCall : prepared.rip = base+BitVec.ofNat 64 (negSite y).site := by
    rw [nextPC,pc]
    cases y <;> rw [BitVec.add_assoc] <;> rfl
  have preparedSP : prepared.regs.get .rsp = s.regs.get .rsp := by
    rw [show prepared = _ from shape,Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp)]
  have slot : prepared.regs.get .rsp-8#64 = (callSlot c.cpu).base := by
    rw [preparedSP,sp,callSlot_start]
  have grants (p : Val) (inside : DataByte ⟨true,prepared.regs.get .rsp-8#64,8⟩ p) :
      canonical p = true ∧ c.authority.writable p := by
    rw [preparedSP,sp] at inside
    exact stack_slot_write c p inside
  have setup := negate_setup_replay y pc live (listed .wrapper) (c.rights .wrapper)
  have call := child_replay (negSite y) atCall ((congrArg Cpu.ms shape).trans live)
    (setup.keeps_code (c.rights .wrapper) (listed .wrapper)) (c.rights .wrapper) (c.targets (negSite y)) grants
  rw [nextPC,preparedSP] at call
  have whole : LinkedReplay (wrapper base) c.authority s (negateTrace y s) (negateCPU base y s) :=
    setup.append call
  refine ⟨whole,⟨?_,(congrArg Cpu.ms shape).trans live,
    fun i => whole.keeps_code (c.rights i) (listed i),?_,?_,?_,?_⟩⟩
  · cases y <;> rfl
  · rw [workImag_shape]
    change (⟨(prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rdi,48⟩ : Region) = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi),show prepared = _ from shape,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rdi),Regs.get_set_same,sp]
  · rw [imagTemporary_shape]
    change (⟨(prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rsi,48⟩ : Region) = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi),show prepared = _ from shape,Regs.get_set_same,sp]
  · change (⟨(prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rsp,8⟩ : Region) = _
    rw [Regs.get_set_same,slot]
    rfl
  · change (prepared.mem.writeSize .q (prepared.regs.get .rsp-8#64) ((negSite y).resume base)).readSize .q
      ((prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rsp) = _
    rw [Regs.get_set_same,read64_write64]

theorem negate_inputs {base : Val} {c : Invocation base} {s : Cpu} {y : Bool}
    (p : NegPlaced c y s)
    (modulus : BlsFpNeg.X86_64.memoryWords s (negatePool base).base = BlsFpNeg.modulusWords)
    (canonical : (BlsFpNeg.X86_64.memoryWords s (inputAddr s)).value < BlsFpNeg.modulus) :
    NegCall (Child.negX.base base) c.authority s :=
  neg_entry c ⟨p.pc,p.live,p.loaded,p.source,p.target,p.link,p.returnAddress,modulus,canonical⟩

structure NegReturned {base : Val} (c : Invocation base) (y : Bool) (s : Cpu) : Prop where
  pc : s.rip = (negSite y).resume base
  sp : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64
  live : s.ms = none
  loaded : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s

theorem negate_returned {base : Val} {c : Invocation base} {s : Cpu} {y : Bool}
    (p : NegPlaced c y s)
    (call : NegCall (Child.negX.base base) c.authority s) :
    NegReturned c y (negated s) := by
  have effect := neg_effect call
  refine ⟨effect.pc.trans p.returnAddress,?_,effect.live,?_⟩
  · have atSlot : stackAddr s = (callSlot c.cpu).base := congrArg Region.base p.link
    rw [effect.stack,atSlot,callSlot_start,BitVec.sub_add_cancel]
  · intro i j fits
    let address := i.address c.cpu base + BitVec.ofNat 64 j
    have codeHeld : codeMember base c.cpu address :=
      ⟨i,Crypto.ARM64.Imported.caller_region_contains_offset (i.extent c.cpu base) (c.valid i) j fits⟩
    have outside : ¬(imagTemporary c.cpu).Contains address := fun clash =>
      c.separated address (.inr (imagTemporary_inside c clash)) (.inl codeHeld)
    have delta : 48 ≤ (address-resultAddr s).toNat :=
      Crypto.ARM64.Imported.caller_outside_delta (⟨resultAddr s,48⟩ : Region)
        (p.target.symm ▸ imagTemporary_valid c) address (fun clash => outside (p.target ▸ clash))
    have held : (Crypto.X86_64.byteView (negated s).mem).cells address =
        (Crypto.X86_64.byteView s.mem).cells address := by
      rw [effect.mem,BlsFpNeg.X86_64.writeWords]
      exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ delta
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ held)).trans (p.loaded i j fits)

end Crypto.BlsPsi.X86_64.ADX
