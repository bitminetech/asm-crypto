import Proofs.KzgComputeBlobKzgProof.X86Stages
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es : Record} {f : Trace} {image : HashImage}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

theorem Destination.finish (a : Destination image c st u)
    (p : Checked image c env k es v) (h : Conditions image c st) (idle : Idle c v)
    (resume : Resume s u v)
    (pc : v.rip = u.mem.readSize .q (u.regs.get .rsp))
    (bytes : (readWords (Crypto.X86_64.byteView v.mem) (buffers s size).output.base).bytes =
      Crypto.BlsG1Compress.reference (readPoint (Crypto.X86_64.byteView u.mem) (buffers s size).point.base)) :
    ∃ w, Checked image c env (k + 8) (es ++ successLeg base s) w ∧
      Restoring c st w 197 := by
  have after := a.anchor.after resume
  obtain ⟨w,turn⟩ :=
    mark_success env es.length idle.toIntact after (pc.trans a.link)
  have next := p.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,next,turn.intact,turn.resume,turn.pc,.inl rfl,?_,?_⟩
  · rw [a.value,answer,turn.result,if_pos rfl,turn.kept.delivered_eq,delivered,bytes]
  · intro ne
    exact (ne turn.result).elim

#print axioms Destination.finish

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
