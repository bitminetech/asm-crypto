import Proofs.Secp256k1PointDouble.X86Arguments
import Proofs.X86_64.FieldReplay
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (read64_write64)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch fetch_loaded)
open Crypto.P256.PointLoad.X86_64 (decodeChunk)
open PointDoubleImage.X86_64 (instructions callSites)

set_option maxRecDepth 19000
set_option maxHeartbeats 8000000

abbrev CallIndex := Fin 18

def operation (i : CallIndex) : Operation := schedule[i.val]'(i.isLt)
def callOffset (i : CallIndex) : Nat := callSites[i.val]!
def argumentOffset (i : CallIndex) : Nat := callOffset i - (((arguments (operation i)).map Instr.len).sum)
def linkOffset (i : CallIndex) : Nat := callOffset i + 5

def displacement (i : CallIndex) : BitVec 64 :=
  BitVec.ofInt 64 (target (operation i).kind - (linkOffset i : Int))

def jump (i : CallIndex) : Instr := ⟨.call (.rel (displacement i)), 5⟩
def entered (i : CallIndex) (s : Cpu) : Cpu := step (jump i) (execute (arguments (operation i)) s)

structure Entered (base : Val) (i : CallIndex) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofInt 64 (target (operation i).kind)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (linkOffset i))
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (linkOffset i)
  output : t.regs.get .rcx = argumentAddress s (operation i).dst
  left : t.regs.get .rdi = argumentAddress s (operation i).left
  right : t.regs.get .rsi = argumentAddress s (operation i).right
  modulus : t.regs.get .rdx = s.regs.get .r15
  parentModulus : t.regs.get .r15 = s.regs.get .r15
  parentOutput : t.regs.get .rbx = s.regs.get .rbx
  parentCoefficient : t.regs.get .r14 = s.regs.get .r14
  live : t.ms = none

private theorem offsets (i : CallIndex) :
    argumentOffset i + (((arguments (operation i)).map Instr.len).sum) = callOffset i ∧
    BitVec.ofNat 64 (linkOffset i) + displacement i = BitVec.ofInt 64 (target (operation i).kind) := by
  have all : ∀ j : CallIndex,
      argumentOffset j + (((arguments (operation j)).map Instr.len).sum) = callOffset j ∧
      BitVec.ofNat 64 (linkOffset j) + displacement j = BitVec.ofInt 64 (target (operation j).kind) := by
    decide +kernel
  exact all i

theorem entered_effect (base : Val) (i : CallIndex) (s : Cpu) (live : s.ms = none)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (canonicalTarget : canonical (base + BitVec.ofInt 64 (target (operation i).kind)) = true) :
    Entered base i s (entered i s) := by
  let args := execute (arguments (operation i)) s
  have prep : Prepared (operation i) s args := prepare _ _ live
  have ready : args.rip = base + BitVec.ofNat 64 (callOffset i) := by
    rw [prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add, (offsets i).1]
  have returns : args.rip + 5#64 = base + BitVec.ofNat 64 (linkOffset i) := by
    rw [ready, BitVec.add_assoc, show 5#64 = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add]
    rfl
  have branch : args.rip + 5#64 + displacement i = base + BitVec.ofInt 64 (target (operation i).kind) := by
    rw [returns, BitVec.add_assoc, (offsets i).2]
  have shape : entered i s = { args with
      regs := args.regs.set .rsp (s.regs.get .rsp - 8#64),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (linkOffset i)),
      rip := base + BitVec.ofInt 64 (target (operation i).kind) } := by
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
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r14)).trans prep.parentCoefficient, prep.live⟩
  · change (args.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp = _
    exact Regs.get_set_same _ _ _
  · change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) _).readSize .q ((args.regs.set .rsp _).get .rsp) = _
    rw [Regs.get_set_same]
    exact read64_write64 _ _ _

theorem jump_linked (i : CallIndex) :
    decodeAt decodeChunk instructions (callOffset i) = some (jump i) := by
  have all : ∀ j : CallIndex,
      decodeAt decodeChunk instructions (callOffset j) = some (jump j) := by decide +kernel
  exact all i

theorem jump_fetch {base : Val} {s : Cpu} (i : CallIndex)
    (site : s.rip = base + BitVec.ofNat 64 (callOffset i))
    (bytes : loaded instructions base s) :
    fetch decodeChunk instructions base s = some (jump i) := by
  have fits : ∀ j : CallIndex, callOffset j < 2 ^ 64 := by decide +kernel
  exact fetch_loaded bytes site (fits i) (jump_linked i)

end Crypto.Secp256k1.PointDouble.X86_64
