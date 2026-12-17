import Proofs.KzgG1Lincomb.RISCVEntryTrace
import Proofs.KzgFk20.RISCVReserve
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.X25519.Invert.RISCV64 (Op observations scalar)
theorem args_public (s t : CPU) (pc : s.pc = t.pc) :
    observations pointers s = observations pointers t := by
  simp (config := {decide := true}) [observations,pointers,setupOps,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store]


theorem entry_public (h : w.Initial b s) (g : w.Initial b' t) :
    entryEvents s = entryEvents t ∧ (entryEvents s).length ≤ 28 := by
  have pc := h.site.trans g.site.symm
  have sp : s.reg 2#5 = t.reg 2#5 := congrArg Stack.top (h.frame.symm.trans g.frame)
  unfold entryEvents
  constructor
  · have a := save_effect s
    have b := save_effect t
    have eq : (saved s).pc = (saved t).pc := by rw [a.pc,b.pc,pc]
    rw [capture_bytes,Crypto.X25519.Invert.RISCV64.observations_append,Crypto.X25519.Invert.RISCV64.observations_append,
      show observations saveCode s = observations saveCode t from G1Lincomb.RISCV64.save_public pc sp]
    unfold saved at eq
    rw [args_public _ _ eq]
  · change 24 ≤ 28
    decide

#print axioms entry_public

end Session

end Crypto.Kzg.Fk20.RISCV64
