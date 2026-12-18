import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsAggregate.RISCVFragments

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

namespace Crypto.BlsAggregate.RISCV64
open Crypto.BlsAggregate.Image
open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.AES128CTR.RISCV64 (Op observations)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

inductive Child where | parse | add | compress deriving DecidableEq

def Child.site : Child → Nat
  | .parse => 190
  | .add => 202
  | .compress => 226

def Child.delta : Child → Int
  | .parse => riscvUncompressDelta
  | .add => riscvAddDelta
  | .compress => riscvCompressDelta

def Child.receiver (c : Child) (base : Addr) := base + BitVec.ofInt 64 c.delta
def Child.link (c : Child) (base : Addr) := base + BitVec.ofNat 64 (c.site + 4)

def Child.entered (c : Child) (s : CPU) := execute [callAt c.site c.delta] s
def Child.events (c : Child) (s : CPU) := observations [callAt c.site c.delta] s

theorem Child.effect (c : Child) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 c.site) :
    let t := c.entered s
    t.pc = c.receiver base ∧ t.reg 1#5 = c.link base ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 10#5 = s.reg 10#5 ∧ t.reg 11#5 = s.reg 11#5 ∧ t.reg 12#5 = s.reg 12#5 ∧
    t.mem = s.mem ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧ t.reg 22#5 = s.reg 22#5 := by
  cases c <;> simp (config := {decide := true}) [entered,callAt,execute,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,pc,receiver,site,link,delta,
    riscvAddDelta,riscvUncompressDelta,riscvCompressDelta,BitVec.add_assoc]

theorem Child.replay (c : Child) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 c.site)
    (code : Loaded riscvInstructions base s.mem)
    (rights : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (c.events s) (c.entered s) := by
  exact fragment_replay (ops := [callAt c.site c.delta])
    (by cases c <;> decide +kernel) pc code rights ⟨rfl,trivial⟩

#print axioms Child.effect
#print axioms Child.replay

end Crypto.BlsAggregate.RISCV64
