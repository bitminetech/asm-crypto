import Proofs.KzgComputeKzgProof.RISCVStages
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Trace}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

def encodeLeg (base : Addr) (s : CPU) : Trace := encodeTrace base
def successLeg (base : Addr) (s : CPU) : Trace :=
  successTrace base

structure AtWrite (c : Invocation rom base s size) (st : TrustedSetup) (v : CPU) : Prop where
  entry : Writing c v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 134#64
  value : reference size st (source s) (inputZ s) = (0,some
    (⟨(readWords v.mem (buffers s size).output.base).bytes⟩,
      FrToBytes.referenceBytes (Crypto.ChaCha20.readBytes v.mem (buffers s size).value.base 32)))

theorem Destination.finish (a : Destination c st u)
    (p : Checked c env k es m v) (h : Conditions c st) (idle : Idle c v)
    (resume : Resume s u v)
    (pc : v.pc = u.reg 1#5)
    (bytes : (readWords v.mem (buffers s size).output.base).bytes =
      Crypto.BlsG1Compress.reference (readPoint u.mem (buffers s size).point.base))
    (y : v.reg 22#5 = u.reg 22#5) (offset : v.reg 24#5 = u.reg 24#5)
    (value : ∀ p, (buffers s size).value.Contains p → v.mem.cells p = u.mem.cells p) :
    ∃ new w, Checked c env (k + 8) (es ++ encodeLeg base s) new w ∧ AtWrite c st w := by
  have after := a.anchor.after resume
  obtain ⟨new,w,turn⟩ :=
    launch_encode env es.length (env.board.of_system p.system) p.state idle a.call.fit after (pc.trans a.link)
      (y.trans a.y) (offset.trans a.scalar)
  have next := p.step turn.run (by change 3 ≤ 8;decide)
  have fit := a.call.ready
  have eq : readWords w.mem (buffers s size).output.base = readWords v.mem (buffers s size).output.base :=
    Crypto.BlsFp2Mul.read_field_agree _ c.mapping.output (fun p hp =>
      (turn.kept.output p (.inl hp)))
  have val : BatchInverse.residue w.mem (buffers s size).value.base =
      BatchInverse.residue u.mem (buffers s size).value.base :=
    BatchInverse.scalar_same (a := (buffers s size).value) fit.value_valid rfl
      (fun p hit => ((turn.kept.scratch p (fit.value_inside p hit))).trans (value p hit))
  refine ⟨_,_,next,⟨turn.call,turn.args,turn.intact,h.encode⟩,turn.anchor,turn.link,?_⟩
  rw [a.value,eq,bytes,← ExtendedCells.serialized,val,ExtendedCells.serialized]
  rfl

theorem AtWrite.finish (a : AtWrite c st u) (p : Checked c env k es m u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : WriteRun a.entry env es.length board initial f n v)
    (bound : f.length ≤ encodeLimit) :
    ∃ new w, Checked c env (k + encodeLimit + 8) ((es ++ f) ++ successLeg base s) new w ∧
      Restoring c st w 136 := by
  have after := a.anchor.after run.resume
  have past := p.write run bound
  obtain ⟨new,w,turn⟩ :=
    mark_success env (es ++ f).length (env.board.of_system past.system) past.state run.idle.toIntact after (run.pc.trans a.link)
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  have eq : readWords v.mem (buffers s size).output.base = readWords u.mem (buffers s size).output.base :=
    Crypto.BlsFp2Mul.read_field_agree _ c.mapping.output (fun p hp =>
      (run.proof_bytes p hp))
  refine ⟨_,_,next,turn.intact,turn.resume,turn.pc,.inl rfl,?_,?_⟩
  · rw [a.value,answer,turn.result,if_pos rfl,turn.kept.delivered_eq,delivered,eq,run.value]
  · intro ne
    exact (ne turn.result).elim

#print axioms AtWrite.finish

end Crypto.Kzg.ComputeKzgProof.RISCV64
