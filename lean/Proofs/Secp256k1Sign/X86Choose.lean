import Proofs.Secp256k1Sign.X86Calculation
import Proofs.Secp256k1Sign.X86ChoiceReplay
import Proofs.Secp256k1Sign.X86CopyLinked

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] runOps parentTrace generatorX scalarCalls eligible

theorem copy_grants {a} {s : Cpu} (w : AuthorityWindow a (s.regs.get .rsp) 920) :
    CopyAccess a s := by
  have src := (w.permit (w.toSpace.slot 712 64 (by decide))).1
  have dst := w.permit (w.toSpace.slot 128 64 (by decide))
  constructor <;> intro i hi
  · exact Crypto.P256.PointLoad.X86_64.permits_read dst.1 (8 * i) 8
      (by change 8 * i + 8 ≤ 64; omega)
  · exact Crypto.P256.PointLoad.X86_64.permits_read src (8 * i) 8
      (by change 8 * i + 8 ≤ 64; omega)
  · exact Crypto.P256.PointLoad.X86_64.permits_write dst.2 (8 * i) 8
      (by change 8 * i + 8 ≤ 64; omega)

def packedState (s : Cpu) := runOps packCode s
def pickedState (s : Cpu) := runOps selectCode (packedState s)
def chosenState (s : Cpu) := runOps copyStart (pickedState s)
def chooseTrace (s : Cpu) := parentTrace packAndSelect s ++ parentTrace copyStart (pickedState s)

structure Choose (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (nonce : Nat) (z : Slots) (point : Words) : Prop where
  context : ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) s
  pc : s.rip = base + BitVec.ofNat 64 (scalarPC 9)
  flags : SelectionInput s z.full (valid nonce) (nonzero (reduceOrder point))
  slots : SlotsAt (byteView s.mem) (s.regs.get .rsp) z
  value : point.value = generatorX (operand nonce)
  signature : (sWords s).value = scalarCalls (point.value % order) d.val e.val (operand nonce).val
  input : (readLimbs (byteView s.mem) (s.regs.get .rsp + 712#64)).value = point.value
  target : canonical (base + 0x784#64) = true

variable {os base a other nonce d e z point} {s t : Cpu}

theorem Choose.pack (h : Choose os base a s d e nonce z point) : Packed s (packedState s) :=
  pack_effect s h.flags.live

theorem Choose.pick (h : Choose os base a s d e nonce z point) :
    SelectionResult (packedState s) (pickedState s) z.full (eligible nonce point (sWords s)) :=
  candidate_choice h.flags h.pack

theorem Choose.position (h : Choose os base a s d e nonce z point) :
    (pickedState s).rip = base + 0x782#64 := by
  rw [h.pick.pc,h.pack.pc,h.pc,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem Choose.first (h : Choose os base a s d e nonce z point) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (parentTrace packAndSelect s) (pickedState s) := by
  have run := choice_replay h.flags h.pc h.context.point.code
    (h.context.read_slot 808 (by decide)) (h.context.write_slot 744 (by decide))
  have eq : runOps packAndSelect s = pickedState s := by
    rw [packAndSelect,Crypto.Poly1305.X86_64.execute_append]
    rfl
  rw [eq] at run
  exact run

theorem Choose.replay (h : Choose os base a s d e nonce z point) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (chooseTrace s) (chosenState s) := by
  have path := h.first
  have code := h.context.point.code
  have keep : BoundCode os base a (pickedState s) :=
    ⟨path.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded,code.rights⟩
  exact path.append (copy_start_replay h.position keep h.pick.live)

theorem Choose.start (h : Choose os base a s d e nonce z point) : CopyStarted (pickedState s) (chosenState s) :=
  copy_start_effect _ h.pick.live

theorem Choose.stack (h : Choose os base a s d e nonce z point) : (chosenState s).regs.get .rsp = s.regs.get .rsp :=
  h.start.stack.trans (h.pick.stack.trans h.pack.stack)

theorem Choose.paired {d₂ e₂ nonce₂ z₂ point₂} (h : Choose os base a s d e nonce z point)
    (g : Choose os base other t d₂ e₂ nonce₂ z₂ point₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    chooseTrace s = chooseTrace t := by
  apply congrArg₂ List.append
  · exact choice_public (h.pc.trans g.pc.symm) stack h.flags.live g.flags.live
  · exact copy_start_public (h.position.trans g.position.symm)

end Crypto.Secp256k1.Sign.X86_64
