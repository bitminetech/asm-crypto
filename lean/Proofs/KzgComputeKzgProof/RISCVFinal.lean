import Proofs.KzgComputeKzgProof.RISCVAnswer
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

def finalBound := encodeBound

variable {base : Addr} {s t u v : CPU} {size k : Nat} {es : Trace}
    {c : Invocation rom base s size} {d : Invocation rom base t size}
    {env : Environment rom base s size} {alt : Environment rom base t size} {m n : Machine}

variable {other : TrustedSetup}

theorem Public.write (same : Public s t size) (one : Conditions c st) (two : Conditions d other)
    (p : Checked c env k es m u) (q : Checked d alt k es n v)
    (a : AtWrite c st u) (b : AtWrite d other v) :
    ∃ events x y, Done c st env (k + encodeLimit + 8 + 16) events x ∧
      Done d other alt (k + encodeLimit + 8 + 16) events y := by
  have eq : successLeg base s = successLeg base t := by rfl
  obtain ⟨f,x,y,_,_,bound,left,right⟩ :=
    write_pair a.entry b.entry env alt es.length (env.board.of_system p.system) p.state
      (alt.board.of_system q.system) q.state same.areas same.stack_eq (a.link.trans b.link.symm)
  obtain ⟨_,_,l,r⟩ := a.finish p left bound
  obtain ⟨_,_,h,z⟩ := b.finish q right bound
  rw [← eq] at h
  exact same.exit l h r z

theorem Public.encode (same : Public s t size) (one : Conditions c st) (two : Conditions d other)
    (p : Checked c env k es m u) (q : Checked d alt k es n v)
    (a : Destination c st u) (b : Destination d other v) :
    ∃ events x y, Done c st env (k + finalBound + 8 + encodeLimit + 8 + 16) events x ∧
      Done d other alt (k + finalBound + 8 + encodeLimit + 8 + 16) events y := by
  have eq : encodeLeg base s = encodeLeg base t := by rfl
  have west : Encoding c u := ⟨a.call,a.args,a.intact,one.compress,one.window a.call.fit,a.valid⟩
  have east : Encoding d v := ⟨b.call,b.args,b.intact,two.compress,two.window b.call.fit,b.valid⟩
  obtain ⟨f,x,y,_,_,bound,left,right⟩ :=
    encode_pair west east env alt es.length (env.board.of_system p.system) p.state
      (alt.board.of_system q.system) q.state same.areas same.stack_eq (a.link.trans b.link.symm)
  have lim : f.length ≤ finalBound := bound.trans (Nat.le_refl _)
  obtain ⟨_,_,l,r⟩ := a.finish (p.compress left lim) one left.idle left.resume left.pc left.bytes
      left.y left.offset left.value
  obtain ⟨_,_,h,z⟩ := b.finish (q.compress right lim) two right.idle right.resume right.pc right.bytes
      right.y right.offset right.value
  rw [← eq] at h
  exact same.write one two l h r z

#print axioms Public.encode
end Crypto.Kzg.ComputeKzgProof.RISCV64
