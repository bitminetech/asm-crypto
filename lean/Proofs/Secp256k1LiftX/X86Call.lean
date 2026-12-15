import Proofs.Secp256k1LiftX.X86Prepare
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.LiftX.X86_64

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

open LiftXImage.X86_64 (mulTarget addTarget subTarget powTarget)

def targetOffset (i : CallIndex) : Nat :=
  match (plan i).op with
  | .field .mul => mulTarget
  | .field .add => addTarget
  | .field .sub => subTarget
  | .power => powTarget

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (read64_write64)

def branchOffset (i : CallIndex) : Nat := argumentOffset i + ((callArguments i).map Instr.len).sum
def linkOffset (i : CallIndex) : Nat := branchOffset i + 5
def displacement (i : CallIndex) : BitVec 64 := BitVec.ofNat 64 (targetOffset i - linkOffset i)
def callInstruction (i : CallIndex) : Instr := ⟨.call (.rel (displacement i)), 5⟩

theorem branch_link : ∀ i : CallIndex, atOffset (branchOffset i) = some (callInstruction i) := by decide +kernel

private theorem call_advance : ∀ i : CallIndex,
    BitVec.ofNat 64 (linkOffset i) + displacement i = BitVec.ofNat 64 (targetOffset i) := by decide +kernel

def entered (i : CallIndex) (s : Cpu) : Cpu := step (callInstruction i) (execute (callArguments i) s)

structure EnteredCall (i : CallIndex) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (targetOffset i)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (linkOffset i)
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (linkOffset i))
  target : t.regs.get .rcx = slotAddress s (plan i).result
  left : t.regs.get .rdi = slotAddress s (plan i).left
  right : t.regs.get .rsi = argumentValue s (plan i).right
  constants : t.regs.get .rdx = s.regs.get .r15
  output : t.regs.get .rbx = s.regs.get .rbx
  input : t.regs.get .rbp = s.regs.get .rbp
  tag : t.regs.get .r12 = s.regs.get .r12
  pool : t.regs.get .r15 = s.regs.get .r15
  live : t.ms = none

theorem enter_call_effect (i : CallIndex) (base : Val) (s : Cpu) (live : s.ms = none)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (canonicalTarget : canonical (base + BitVec.ofNat 64 (targetOffset i)) = true) :
    EnteredCall i base s (entered i s) := by
  let ready := execute (callArguments i) s
  have prep := prepare_arguments i s live
  have readyPC : ready.rip = base + BitVec.ofNat 64 (branchOffset i) := by
    rw [show ready.rip = _ from prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have returns : ready.rip + 5#64 = base + BitVec.ofNat 64 (linkOffset i) := by
    rw [readyPC, BitVec.add_assoc, show 5#64 = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add]
    rfl
  have jump : ready.rip + 5#64 + displacement i = base + BitVec.ofNat 64 (targetOffset i) := by
    rw [returns, BitVec.add_assoc, call_advance]
  have shape : entered i s = { ready with
      regs := ready.regs.set .rsp (s.regs.get .rsp - 8#64),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (linkOffset i)),
      rip := base + BitVec.ofNat 64 (targetOffset i) } := by
    change step ⟨.call (.rel (displacement i)), 5⟩ ready = _
    rw [step_call_rel _ prep.live (by rwa [jump]), jump, returns, prep.stack, prep.memory]
    rfl
  rw [shape]
  refine ⟨rfl, ?_, ?_, rfl,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rcx)).trans prep.result,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans prep.left,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans prep.right,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)).trans prep.constants,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans prep.output,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbp)).trans prep.input,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r12)).trans prep.tag,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r15)).trans prep.pool, prep.live⟩
  · change (ready.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp = _
    exact Regs.get_set_same _ _ _
  · change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) _).readSize .q ((ready.regs.set .rsp _).get .rsp) = _
    rw [Regs.get_set_same]
    exact read64_write64 _ _ _

end Crypto.Secp256k1.LiftX.X86_64
