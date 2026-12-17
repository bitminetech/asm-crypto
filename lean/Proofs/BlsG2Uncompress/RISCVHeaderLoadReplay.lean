import Proofs.BlsG2Uncompress.RISCVHeaderReplay

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem header_load_data (s : CPU)
    (grant : (Access.read (s.reg 9#5) .byte).permitted s.mem = true) :
    DataGrants [readHeader] s := by
  simpa (config := {decide := true}) [DataGrants, readHeader, insn, Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, scalar] using grant

theorem header_load_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 0x20#64) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s)
    (grant : (Access.read (s.reg 9#5) .byte).permitted s.mem = true) :
    Replay base s (observations [readHeader] s) (execute [readHeader] s) :=
  fragment_replay header_checked pc image entry (header_load_data s grant)

theorem header_load_observations (s t : CPU) (pc : s.pc = t.pc) (input : s.reg 9#5 = t.reg 9#5) :
    observations [readHeader] s = observations [readHeader] t := by
  simp (config := {decide := true}) [observations, readHeader, insn, Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, scalar, pc, input]

theorem header_load_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x20#64) (pcT : t.pc = base + 0x20#64)
    (input : s.reg 9#5 = t.reg 9#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (grantS : (Access.read (s.reg 9#5) .byte).permitted s.mem = true)
    (grantT : (Access.read (t.reg 9#5) .byte).permitted t.mem = true) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute [readHeader] s) ∧
      Replay base t events (execute [readHeader] t) := by
  refine ⟨observations [readHeader] s, (by simp only [Crypto.AES128CTR.RISCV64.observations_length]; decide), header_load_linked s pcS imageS entryS grantS, ?_⟩
  rw [header_load_observations s t (pcS.trans pcT.symm) input]
  exact header_load_linked t pcT imageT entryT grantT

#print axioms header_load_data
#print axioms header_load_linked
#print axioms header_load_observations
#print axioms header_load_paired

end Crypto.BlsG2Uncompress.RISCV64
