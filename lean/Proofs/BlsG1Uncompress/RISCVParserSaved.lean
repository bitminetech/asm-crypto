import Proofs.BlsG1Uncompress.RISCVFiniteParserAccept

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy)

theorem finite_parser_entered_saved (base : Addr) (s : CPU) (r : Reg)
    (copyKeep : ∀ op ∈ copySetup, op.registerTarget ≠ some r)
    (loopKeep : ∀ op ∈ copyLoop, op.registerTarget ≠ some r)
    (maskKeep : ∀ op ∈ clearFlags, op.registerTarget ≠ some r)
    (setupKeep : ∀ op ∈ parserSetup, op.registerTarget ≠ some r)
    (notLink : r ≠ 1#5) : (finiteParserEntered base s).reg r = s.reg r := by
  have step (ops : List Crypto.AES128CTR.RISCV64.Op) (u : CPU)
      (keep : ∀ op ∈ ops, op.registerTarget ≠ some r) : (execute ops u).reg r = u.reg r :=
    Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ keep
  have copy (n : Nat) : (runCopy (execute copySetup s) n).reg r = s.reg r := by
    induction n with
    | zero => exact step copySetup s copyKeep
    | succ n ih =>
      change (execute copyLoop (runCopy (execute copySetup s) n)).reg r = s.reg r
      exact (step copyLoop _ loopKeep).trans ih
  have prepared : (finitePrepared s).reg r = s.reg r :=
    (step clearFlags _ maskKeep).trans (copy 6)
  have setup : (finiteParserSetup s).reg r = s.reg r :=
    (step parserSetup _ setupKeep).trans prepared
  have ne : (1#5).toNat ≠ r.toNat := by
    intro h; apply notLink; apply BitVec.eq_of_toNat_eq; simpa using h.symm
  unfold finiteParserEntered
  simp only [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set, ne, ↓reduceIte]
  simpa only [Crypto.RISCV64.CPU.reg] using setup

theorem finite_parser_output_pointer (base : Addr) (s : CPU) :
    (finiteParserEntered base s).reg 18#5 = s.reg 18#5 :=
  finite_parser_entered_saved base s 18#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide)

theorem finite_parser_header (base : Addr) (s : CPU) :
    (finiteParserEntered base s).reg 19#5 = s.reg 19#5 :=
  finite_parser_entered_saved base s 19#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide)

end Crypto.BlsG1Uncompress.RISCV64
