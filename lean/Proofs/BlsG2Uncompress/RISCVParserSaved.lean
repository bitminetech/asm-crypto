import Proofs.BlsG2Uncompress.RISCVParserGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy)

theorem finite_prepared_saved (s : CPU) (r : Reg)
    (copyKeep : ∀ op ∈ copySetup, op.registerTarget ≠ some r)
    (loopKeep : ∀ op ∈ copyLoop, op.registerTarget ≠ some r)
    (maskKeep : ∀ op ∈ clearFlags, op.registerTarget ≠ some r)
    : (finitePrepared s).reg r = s.reg r := by
  have step (ops : List Crypto.AES128CTR.RISCV64.Op) (u : CPU)
      (keep : ∀ op ∈ ops, op.registerTarget ≠ some r) : (execute ops u).reg r = u.reg r :=
    Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ keep
  have copy (n : Nat) : (runCopy (execute copySetup s) n).reg r = s.reg r := by
    induction n with
    | zero => exact step copySetup s copyKeep
    | succ n ih =>
      change (execute copyLoop (runCopy (execute copySetup s) n)).reg r = s.reg r
      exact (step copyLoop _ loopKeep).trans ih
  exact (step clearFlags _ maskKeep).trans (copy 12)

open Crypto.BlsFpCanonical.RISCV64 (savedReg)

structure Anchored (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  header : t.reg 19#5 = s.reg 19#5

variable {base : Addr} {s t u : CPU} {high : Bool}

theorem Anchored.trans (a : Anchored s t) (b : Anchored t u) : Anchored s u :=
  ⟨b.stack.trans a.stack, b.input.trans a.input, b.output.trans a.output, b.header.trans a.header⟩

theorem Anchored.enter (h : Anchored s t) (site : CallSite) (base : Addr) :
    Anchored s (entered site base t) :=
  let a := entered_effect site base t
  h.trans ⟨a.stack, a.input, a.output, a.header⟩

theorem Anchored.parsed (h : Anchored s t) (p : Parsed t u) : Anchored s u :=
  h.trans ⟨p.stack, p.saved ⟨2, by decide⟩, p.saved ⟨3, by decide⟩, p.saved ⟨4, by decide⟩⟩

theorem Anchored.status (h : Anchored s t) (site : StatusSite) :
    Anchored s (execute [site.branch] t) :=
  let a := route_status site t
  h.trans ⟨a.stack, a.input, a.output, a.header⟩

theorem prepared_anchors (s : CPU) (copy : FiniteCopyAccess s) : Anchored s (finitePrepared s) := by
  exact ⟨finite_prepared_stack s copy,
    finite_prepared_saved s 9#5 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    finite_prepared_saved s 18#5 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    finite_prepared_saved s 19#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem high_at (base : Addr) (s : CPU) (copy : FiniteCopyAccess s) :
    ParserAt base s (finiteParserEntered base s) true := by
  obtain ⟨a,b,c⟩ := finite_parser_registers base s copy
  have d := entered_effect .parseHigh base (finitePrepared s)
  exact ⟨a,b,c,d.resume,d.pc⟩

theorem low_at (base : Addr) (h : Anchored s t) :
    ParserAt base s (entered .parseLow base t) false := by
  have e := entered_effect .parseLow base t
  exact ⟨e.first.trans (congrArg (· + 336#64) h.stack),
    e.second.trans (h.stack.trans (BitVec.add_zero _).symm), e.stack.trans h.stack, e.resume, e.pc⟩

theorem Parsed.after_status (pos : ParserAt base s t high) (h : Parsed t u) :
    (execute [(parserSite high).branch] u).pc = base +
      (if (Crypto.BlsFpFromBytes.reference (parserInput t)).isSome then
        (if high then 0x148#64 else 0x152#64) else 0x20e#64) := by
  rw [(route_status _ _).pc, h.pc, pos.resume, h.status, Crypto.BlsFpFromBytes.status,
    parserResume, BitVec.add_assoc]
  cases high <;> cases Crypto.BlsFpFromBytes.reference (parserInput t) <;> rfl

#print axioms finite_prepared_saved
#print axioms Anchored.trans
#print axioms Anchored.enter
#print axioms Anchored.parsed
#print axioms Anchored.status
#print axioms prepared_anchors
#print axioms high_at
#print axioms low_at
#print axioms Parsed.after_status

end Crypto.BlsG2Uncompress.RISCV64
