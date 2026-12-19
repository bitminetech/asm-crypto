import Proofs.BlsVerify.RISCVVia
import Proofs.BlsCoreVerify.RISCVEntry
import Proofs.BlsVerify.Landing
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : CPU}

attribute [local irreducible] start checked


def coreBase (base : Addr) := base + BitVec.ofInt 64 riscvCoreDelta

structure Entered (site : CallSite) (base : Addr) (s t : CPU) : Prop where
  first : t.reg 10#5 = s.reg 10#5
  second : t.reg 11#5 = s.reg 11#5
  third : t.reg 12#5 = s.reg 12#5
  fourth : t.reg 13#5 = s.reg 13#5 + 8#64
  output : t.reg 14#5 = s.reg 14#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  link : t.reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4)
  pc : t.pc = base + BitVec.ofInt 64 site.delta
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5

theorem entered_effect (base : Addr) (s : CPU) : Entered .core base s (entered .core base s) := by
  constructor <;> simp (config := {decide := true}) [entered,CallSite.arguments,execute,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance]

theorem Entry.step (_p : Entry l msg dst base a) (_fit : l.fits) :
    Entered .core base (checked a) (launch base a) := entered_effect base _


attribute [local irreducible] launch

theorem Entry.landing (p : Entry l msg dst base a) (fit : l.fits) :
    Landing (stack a) (BlsCoreVerify.RISCV64.Stages.stack (launch base a)) (memory (start a)) (memory (launch base a)) := by
  have e := p.step fit
  have sp : (launch base a).reg 2#5 = (stack a).child := by
    rw [e.stack,p.checked_stack]
    exact (BitVec.sub_zero _).symm
  refine ⟨⟨sp,by change 4080 ≤ 4080;exact le_rfl⟩,?_,?_⟩

  · unfold memory
    rw [e.memory]
    unfold checked
    exact .refl _
  · intro p _
    unfold memory
    rw [e.memory]
    unfold checked
    rfl

theorem Entry.child_regs (p : Entry l msg dst base a) (fit : l.fits) :
    BlsCoreVerify.RISCV64.Stages.EntryRegs l.child msg (coreBase base) (launch base a) := by
  have h := p.step fit
  have r := p.checked_regs
  exact ⟨h.pc,h.first.trans r.key,h.second.trans r.message,h.third.trans r.signature,
    h.fourth.trans (congrArg (· + 8#64) r.work),h.output.trans r.output⟩

theorem Entry.sent (p : Entry l msg dst base a) (fit : l.fits) :
    Frame (stack a) (memory a) (memory (launch base a)) :=
  (p.landing fit).frame p.effect p.inputs.room

theorem Entry.worker (p : Entry l msg dst base a) (fit : l.fits) :
    BlsCoreVerify.Arguments l.child (BlsCoreVerify.RISCV64.Stages.stack (launch base a)) msg dst ∧
    BlsCoreVerify.Contents l.child msg dst (memory (launch base a)) :=
  ⟨p.inputs.worker fit (p.landing fit).nested,
   ((p.sent fit).saved p.inputs p.data).toContents⟩

#print axioms entered_effect
#print axioms Entry.step
#print axioms Entry.landing
#print axioms Entry.child_regs
#print axioms Entry.sent
#print axioms Entry.worker

end Crypto.BlsVerify.RISCV64.Stages
