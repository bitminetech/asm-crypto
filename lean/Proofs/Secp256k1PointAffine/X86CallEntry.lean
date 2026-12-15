import Proofs.Secp256k1PointAffine.X86Arguments
import Proofs.X86_64.FieldReplay
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (read64_write64)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch fetch_loaded)
open Crypto.P256.PointLoad.X86_64 (decodeChunk)
open PointAffineImage.X86_64 (instructions)

set_option maxRecDepth 19000
set_option maxHeartbeats 8000000

def linkOffset (i : ProductIndex) : Nat := callOffset i + 5

def displacement (i : ProductIndex) : BitVec 64 :=
  BitVec.ofNat 64 (multiplyOffset - linkOffset i)

def entered (i : ProductIndex) (s : Cpu) : Cpu := step (jump i) (execute (arguments (product i)) s)

structure Entered (base : Val) (i : ProductIndex) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 multiplyOffset
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (linkOffset i))
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (linkOffset i)
  output : t.regs.get .rcx = slotAddress s (product i).output
  left : t.regs.get .rdi = slotAddress s (product i).left
  right : t.regs.get .rsi = slotAddress s (product i).right
  modulus : t.regs.get .rdx = s.regs.get .r15
  parentModulus : t.regs.get .r15 = s.regs.get .r15
  parentOutput : t.regs.get .rbx = s.regs.get .rbx
  parentInput : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14

private theorem offsets (i : ProductIndex) :
    argumentOffset i + (((arguments (product i)).map Instr.len).sum) = callOffset i ∧
    BitVec.ofNat 64 (linkOffset i) + displacement i = BitVec.ofNat 64 multiplyOffset := by
  have all : ∀ j : ProductIndex,
      argumentOffset j + (((arguments (product j)).map Instr.len).sum) = callOffset j ∧
      BitVec.ofNat 64 (linkOffset j) + displacement j = BitVec.ofNat 64 multiplyOffset := by
    decide +kernel
  exact all i

theorem entered_effect (base : Val) (i : ProductIndex) (s : Cpu) (live : s.ms = none)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (canonicalTarget : canonical (base + BitVec.ofNat 64 multiplyOffset) = true) :
    Entered base i s (entered i s) := by
  let args := execute (arguments (product i)) s
  have prep : Prepared (product i) s args := prepare _ _ live
  have ready : args.rip = base + BitVec.ofNat 64 (callOffset i) := by
    rw [prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add, (offsets i).1]
  have returns : args.rip + 5#64 = base + BitVec.ofNat 64 (linkOffset i) := by
    rw [ready, BitVec.add_assoc, show 5#64 = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add]
    rfl
  have branch : args.rip + 5#64 + displacement i = base + BitVec.ofNat 64 multiplyOffset := by
    rw [returns, BitVec.add_assoc, (offsets i).2]
  have shape : entered i s = { args with
      regs := args.regs.set .rsp (s.regs.get .rsp - 8#64),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (linkOffset i)),
      rip := base + BitVec.ofNat 64 multiplyOffset } := by
    change step ⟨.call (.rel (displacement i)), 5⟩ args = _
    rw [step_call_rel _ prep.live (by rwa [branch]), branch, returns, prep.stack, prep.memory]
    rfl
  rw [shape]
  refine ⟨rfl, ?_, rfl, ?_,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rcx)).trans prep.output,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans prep.lhs,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans prep.rhs,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)).trans prep.modulus,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r15)).trans prep.parentModulus,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans prep.parentOutput,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbp)).trans prep.parentInput, prep.live,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r12)).trans prep.r12,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r13)).trans prep.r13,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r14)).trans prep.r14⟩
  · change (args.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp = _
    exact Regs.get_set_same _ _ _
  · change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) _).readSize .q ((args.regs.set .rsp _).get .rsp) = _
    rw [Regs.get_set_same]
    exact read64_write64 _ _ _

theorem jump_linked (i : ProductIndex) :
    decodeAt decodeChunk instructions (callOffset i) = some (jump i) := by
  have all : ∀ j : ProductIndex,
      decodeAt decodeChunk instructions (callOffset j) = some (jump j) := by decide +kernel
  exact all i

theorem jump_fetch {base : Val} {s : Cpu} (i : ProductIndex)
    (site : s.rip = base + BitVec.ofNat 64 (callOffset i))
    (bytes : loaded instructions base s) :
    fetch decodeChunk instructions base s = some (jump i) := by
  have fits : ∀ j : ProductIndex, callOffset j < 2 ^ 64 := by decide +kernel
  exact fetch_loaded bytes site (fits i) (jump_linked i)

end Crypto.Secp256k1.PointAffine.X86_64
