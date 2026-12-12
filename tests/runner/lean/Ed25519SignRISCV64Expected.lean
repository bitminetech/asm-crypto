import Proofs.Ed25519Sign.RISCV64Qualified

open Crypto.Baseline Crypto.Ed25519.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Run)
open Crypto.Reference.Ed25519SignRFC (reference)

example : Stateless.Equal ed25519_sign.requirements := ed25519_sign.equal

example {base} (call : Invocation base) (env : call.Env) events (out : CPU × Machine)
    (claim : execution call env events out) :
    Run env.ambient 0 env.machine call.cpu events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 ∧
    readGpr out.2 3 = readGpr env.machine 3 ∧ readGpr out.2 4 = readGpr env.machine 4 := claim

example {base} (call : Invocation base) (out : CPU) (claim : Result call out) :
    (out.reg 10#5).toNat = (reference call.seed.seed call.hashes.hash.message.bytes).1 ∧
    (∀ i : Fin 64, out.mem.read8 (call.cpu.reg 12#5 + BitVec.ofNat 64 i.val) =
      (reference call.seed.seed call.hashes.hash.message.bytes).2[i.val].toBitVec) ∧
    out.pc = call.cpu.reg 1#5 ∧ out.reg 2#5 = call.cpu.reg 2#5 := by
  rw [claim.status]
  exact ⟨rfl, claim.signature, claim.returns, claim.stack⟩

example {base} (a b : Invocation base) (same : a.PubliclyAgrees b) (ea : a.Env) (eb : b.Env) :
    ∃ outA outB events, execution a ea events outA ∧ execution b eb events outB ∧
      Result a outA.1 ∧ Result b outB.1 ∧ events.length ≤ 40000 * a.hashes.hash.message.bytes.size + 6100000 ∧
      Owned a.scope events ∧ Owned b.scope events :=
  pairedSchedule a b same ea eb
