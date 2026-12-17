import Proofs.KzgComputeKzgProof.X86Stages
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Trace}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

def encodeLeg (base : Val) (s : Cpu) : Trace := encodeTrace base (s.regs.get .rsp - 56#64)
def successLeg (base : Val) (s : Cpu) : Trace :=
  successTrace base

structure AtWrite (c : Invocation rom profile base s size) (st : TrustedSetup) (v : Cpu) : Prop where
  entry : Writing c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 174#64
  value : reference size st (source s) (inputZ s) = (0,some
    (⟨(readWords (Crypto.X86_64.byteView v.mem) (buffers s size).output.base).bytes⟩,
      FrToBytes.referenceBytes (Crypto.ChaCha20.readBytes (Crypto.X86_64.byteView v.mem) (buffers s size).value.base 32)))

theorem Destination.finish (a : Destination c st u)
    (p : Checked c env k es v) (h : Conditions c st) (idle : Idle c v)
    (resume : Resume s u v)
    (pc : v.rip = u.mem.readSize .q (u.regs.get .rsp))
    (bytes : (readWords (Crypto.X86_64.byteView v.mem) (buffers s size).output.base).bytes =
      Crypto.BlsG1Compress.reference (readPoint (Crypto.X86_64.byteView u.mem) (buffers s size).point.base))
    (y : v.regs.get .r15 = u.regs.get .r15) (offset : v.regs.get .r13 = u.regs.get .r13)
    (value : ∀ p, (buffers s size).value.Contains p → (Crypto.X86_64.byteView v.mem).cells p = (Crypto.X86_64.byteView u.mem).cells p) :
    ∃ w, Checked c env (k + 8) (es ++ encodeLeg base s) w ∧ AtWrite c st w := by
  have after := a.anchor.after resume
  obtain ⟨w,turn⟩ :=
    launch_encode env es.length idle a.call.fit after (pc.trans a.link) h.encodePC
      (y.trans a.y) (offset.trans a.poly)
  have next := p.step turn.run (by change 3 ≤ 8;decide)
  rw [after.stack] at next
  have fit := a.call.ready
  have eq : readWords (Crypto.X86_64.byteView w.mem) (buffers s size).output.base = readWords (Crypto.X86_64.byteView v.mem) (buffers s size).output.base :=
    Crypto.BlsFp2Mul.read_field_agree _ c.mapping.output (fun p hp =>
      Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.output p (.inl hp)))
  have val : BatchInverse.residue (Crypto.X86_64.byteView w.mem) (buffers s size).value.base =
      BatchInverse.residue (Crypto.X86_64.byteView u.mem) (buffers s size).value.base :=
    BatchInverse.scalar_same (a := (buffers s size).value) fit.value_valid rfl
      (fun p hit => (Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.value_inside p hit))).trans (value p hit))
  refine ⟨_,next,⟨turn.call,turn.args,turn.intact,h.encode⟩,turn.anchor,turn.link,?_⟩
  rw [a.value,eq,bytes,← ExtendedCells.serialized,val,ExtendedCells.serialized]
  rfl

theorem AtWrite.finish (a : AtWrite c st u) (p : Checked c env k es u)
    (run : WriteRun a.entry env es.length f v)
    (bound : f.length ≤ encodeLimit) :
    ∃ w, Checked c env (k + encodeLimit + 8) ((es ++ f) ++ successLeg base s) w ∧
      Restoring c st w 179 := by
  have after := a.anchor.after run.resume
  have past := p.write run bound
  obtain ⟨w,turn⟩ :=
    mark_success env (es ++ f).length run.idle.toIntact after (run.pc.trans a.link)
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  have eq : readWords (Crypto.X86_64.byteView v.mem) (buffers s size).output.base = readWords (Crypto.X86_64.byteView u.mem) (buffers s size).output.base :=
    Crypto.BlsFp2Mul.read_field_agree _ c.mapping.output (fun p hp =>
      Crypto.Kzg.FrPow.X86_64.same_cell_of_read (run.proof_bytes p hp))
  refine ⟨_,next,turn.intact,turn.resume,turn.pc,.inl rfl,?_,?_⟩
  · rw [a.value,answer,turn.result,if_pos rfl,turn.kept.delivered_eq,delivered,eq,run.value]
  · intro ne
    exact (ne turn.result).elim

#print axioms AtWrite.finish

end Crypto.Kzg.ComputeKzgProof.X86_64
