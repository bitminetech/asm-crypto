import Proofs.KzgComputeBlobKzgProof.RISCVStages
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es : Record} {f : Trace} {image : HashImage}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

theorem Destination.finish (a : Destination image c st u)
    (p : Checked image c env k es m v) (h : Conditions image c st) (idle : Idle c v)
    (resume : Resume s u v)
    (pc : v.pc = u.reg 1#5)
    (bytes : (readWords v.mem (buffers s size).output.base).bytes =
      Crypto.BlsG1Compress.reference (readPoint u.mem (buffers s size).point.base)) :
    ∃ new w, Checked image c env (k + 8) (es ++ successLeg base s) new w ∧
      Restoring c st w 152 := by
  have after := a.anchor.after resume
  obtain ⟨new,w,turn⟩ :=
    mark_success env es.length (env.board.of_system p.system) p.state idle.toIntact after (pc.trans a.link)
  have next := p.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,turn.intact,turn.resume,turn.pc,.inl rfl,?_,?_⟩
  · rw [a.value,answer,turn.result,if_pos rfl,turn.kept.delivered_eq,delivered,bytes]
  · intro ne
    exact (ne turn.result).elim

#print axioms Destination.finish

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
