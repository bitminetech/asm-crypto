import Proofs.BlsAggregateKeys.RISCVFragments

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.BlsAggregateKeys.Image
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.X25519.Invert.RISCV64 (Op execute observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

inductive Child where | validate | add deriving DecidableEq

def Child.site : Child → Nat
  | .validate => 138
  | .add => 150

def Child.delta : Child → Int
  | .validate => riscvValidateDelta
  | .add => riscvAddDelta

def Child.receiver (c : Child) (base : Addr) := base + BitVec.ofInt 64 c.delta
def Child.link (c : Child) (base : Addr) := base + BitVec.ofNat 64 (c.site + 4)

def Child.entered (c : Child) (s : CPU) := execute [linkedCall c.delta c.site] s
def Child.events (c : Child) (s : CPU) := observations [linkedCall c.delta c.site] s

theorem Child.effect (c : Child) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 c.site) :
    let t := c.entered s
    t.pc = c.receiver base ∧ t.reg 1#5 = c.link base ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 10#5 = s.reg 10#5 ∧ t.reg 11#5 = s.reg 11#5 ∧ t.reg 12#5 = s.reg 12#5 ∧
    t.mem = s.mem ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 := by
  obtain ⟨a,b,d,e,f,g,h⟩ := Crypto.BlsG1Mul.Standard.RISCV64.call_effect s base c.delta c.site pc
  refine ⟨a,b,d,e,f,g,h,?_⟩
  simp (config := {decide := true}) [entered,linkedCall, execute, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance, CPU.reg]

theorem Child.replay (c : Child) {entry s : CPU}
    (pc : s.pc = entry.pc + BitVec.ofNat 64 c.site)
    (code : Loaded (imagesAt entry) s.mem)
    (rights : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions entry.pc s) :
    Replay (imagesAt entry) s (c.events s) (c.entered s) := by
  apply call_replay entry s c.delta c.site _ code rights pc
  obtain ⟨_,_,_,_,_,_,_,_,v,_,_,a,_⟩ := fragments entry
  rw [calls_exact.1] at v
  rw [calls_exact.2] at a
  cases c
  · exact v
  · exact a

end Crypto.BlsAggregateKeys.RISCV64
