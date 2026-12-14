import Proofs.Secp256k1ModPow.X86Latch
import Proofs.P256ModMul.X86Frame

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)

inductive ProductSite where
  | square
  | multiply

def ProductSite.squares : ProductSite → Bool
  | .square => true
  | .multiply => false

def ProductSite.offset : ProductSite → Nat
  | .square => 103
  | .multiply => 188

def ProductSite.prepSize : ProductSite → Nat
  | .square => 18
  | .multiply => 16

def ProductSite.rightOffset : ProductSite → Val
  | .square => 32#64
  | .multiply => 0#64

def ProductSite.displacement (site : ProductSite) : Val :=
  BitVec.ofNat 64 (multiplierOffset - (site.offset + site.prepSize + 5))

def ProductSite.call (site : ProductSite) : Instr := ⟨.call (.rel site.displacement), 5⟩

@[simp] theorem square_call : ProductSite.square.call = square := rfl
@[simp] theorem multiply_call : ProductSite.multiply.call = multiply := rfl

def ProductSite.ready (site : ProductSite) (s : Cpu) : Cpu := execute (prepare site.squares) s

def ProductSite.callee (site : ProductSite) (s : Cpu) : Cpu := step site.call (site.ready s)

theorem lea_effect (s : Cpu) (dst : GPR) (live : s.ms = none) :
    step (leaAccumulator dst) s = {s with
      regs := s.regs.set dst (s.regs.get .rsp + 32#64), rip := s.rip + 5#64} := by
  rw [leaAccumulator, step_lea _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, Value.writeView_q, Ea.addr, Ea.offset, BitVec.add_comm]

theorem square_lea (s : Cpu) (dst : GPR) (live : s.ms = none) :
    step (leaSquare dst) s = {s with
      regs := s.regs.set dst (s.regs.get .rsp + 64#64), rip := s.rip + 5#64} := by
  rw [leaSquare, step_lea _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, Value.writeView_q, Ea.addr, Ea.offset, BitVec.add_comm]

def ProductSite.dstOffset (site : ProductSite) : Val := if site.squares then 64 else 32
def ProductSite.leftOffset (site : ProductSite) : Val := if site.squares then 32 else 64

structure Prepared (site : ProductSite) (s out : Cpu) : Prop where
  memory : out.mem = s.mem
  stack : out.regs.get .rsp = s.regs.get .rsp
  result : out.regs.get .rcx = s.regs.get .rsp + site.dstOffset
  left : out.regs.get .rdi = s.regs.get .rsp + site.leftOffset
  right : out.regs.get .rsi = s.regs.get .rsp + site.rightOffset
  table : out.regs.get .rdx = s.regs.get .r12
  pc : out.rip = s.rip + BitVec.ofNat 64 site.prepSize
  live : out.ms = none
  saved : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → out.regs.get r = s.regs.get r

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem ProductSite.prepare_effect (site : ProductSite) (s : Cpu) (live : s.ms = none) : Prepared site s (site.ready s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [ProductSite.ready, ProductSite.squares, prepare, execute,
      lea_effect, square_lea, ProductSite.dstOffset, ProductSite.leftOffset, move_effect, live, ProductSite.rightOffset, ProductSite.prepSize,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  all_goals
    intro r ne₀ ne₁ ne₂ ne₃
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm ne₃), Regs.get_set_ne _ _ _ _ (Ne.symm ne₂),
      Regs.get_set_ne _ _ _ _ (Ne.symm ne₁), Regs.get_set_ne _ _ _ _ (Ne.symm ne₀)]

set_option maxHeartbeats 3200000 in
theorem ProductSite.call_effect (site : ProductSite) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (canonicalTarget : canonical (base + BitVec.ofNat 64 multiplierOffset) = true) :
    site.callee s = { (site.ready s) with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + BitVec.ofNat 64 (site.prepSize + 5)),
      regs := (site.ready s).regs.set .rsp (s.regs.get .rsp - 8#64),
      rip := base + BitVec.ofNat 64 multiplierOffset } := by
  let ready := site.ready s
  have e := site.prepare_effect s live
  have physicalPC : ready.rip + 5#64 + site.displacement = base + BitVec.ofNat 64 multiplierOffset := by
    rw [show ready.rip = _ from e.pc, pc]
    simp only [BitVec.add_assoc]
    have delta : BitVec.ofNat 64 site.offset + (BitVec.ofNat 64 site.prepSize + (5#64 + site.displacement)) =
        BitVec.ofNat 64 multiplierOffset := by cases site <;> decide +kernel
    rw [delta]
  have link : ready.rip + 5#64 = s.rip + BitVec.ofNat 64 (site.prepSize + 5) := by
    rw [show ready.rip = _ from e.pc, BitVec.add_assoc, BitVec.ofNat_add]
  unfold ProductSite.callee ProductSite.call
  rw [step_call_rel _ e.live (by rwa [physicalPC]), physicalPC, link, e.memory, e.stack]
  rfl

end Crypto.Secp256k1.ModPow.X86_64
