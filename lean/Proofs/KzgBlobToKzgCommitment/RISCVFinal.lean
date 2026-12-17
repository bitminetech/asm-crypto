import Proofs.KzgBlobToKzgCommitment.RISCVStages
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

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

def successLeg (base : Addr) (s : CPU) : Trace :=
  successTrace base

theorem Destination.finish (a : Destination c st u)
    (p : Checked c env k es m v) (intact : Intact c v)
    (resume : Resume s u v)
    (pc : v.pc = u.reg 1#5)
    (bytes : (readWords v.mem (buffers s size).output.base).bytes =
      Crypto.BlsG1Compress.reference (readPoint u.mem (buffers s size).point.base)) :
    ∃ n w, Checked c env (k + 8) (es ++ successLeg base s) n w ∧ Restoring c st w 134 := by
  have after := a.anchor.after resume
  obtain ⟨n,w,turn⟩ :=
    mark_success env es.length (env.board.of_system p.system) p.state intact after (pc.trans a.link)
  have next := p.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨n,w,next,turn.intact,turn.resume,turn.pc,.inl rfl,?_,?_⟩
  · rw [a.value,answer,turn.result,if_pos rfl,turn.kept.commitment_eq,commitment,bytes]
  · intro ne
    exact (ne turn.result).elim

def finalBound := encodeBound

variable {base : Addr} {s t u v : CPU} {size k : Nat} {es : Trace}
    {c : Invocation rom base s size} {d : Invocation rom base t size}
    {env : Environment rom base s size} {alt : Environment rom base t size} {m n : Machine}

variable {other : TrustedSetup}

theorem Public.encode (same : Public s t size) (one : Conditions c st) (two : Conditions d other)
    (p : Checked c env k es m u) (q : Checked d alt k es n v)
    (a : Destination c st u) (b : Destination d other v) :
    ∃ events x y, Done c st env (k + finalBound + 8 + 16) events x ∧
      Done d other alt (k + finalBound + 8 + 16) events y := by
  have eq : successLeg base s = successLeg base t := by rfl
  have west : Encoding c u := ⟨a.call,a.args,a.intact,one.compress,one.window a.call.fit,a.valid⟩
  have east : Encoding d v := ⟨b.call,b.args,b.intact,two.compress,two.window b.call.fit,b.valid⟩
  obtain ⟨f,x,y,_,_,bound,left,right⟩ :=
    encode_pair west east env alt es.length (env.board.of_system p.system) p.state
      (alt.board.of_system q.system) q.state same.areas same.stack_eq (a.link.trans b.link.symm)
  have lim : f.length ≤ finalBound := bound.trans (Nat.le_refl _)
  obtain ⟨_,_,l,r⟩ := a.finish (p.compress left lim) left.intact left.resume left.pc left.bytes
  obtain ⟨_,_,h,z⟩ := b.finish (q.compress right lim) right.intact right.resume right.pc right.bytes
  rw [← eq] at h
  exact same.exit l h r z

#print axioms Public.encode
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
