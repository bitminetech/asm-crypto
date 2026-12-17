import Proofs.KzgBlobToKzgCommitment.RISCVEncoded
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
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}


variable {t : CPU} {d : Invocation rom base t size}
theorem encode_pair (a : Encoding c u) (b : Encoding d v)
    (env : Environment rom base s size) (other : Environment rom base t size) (tick : Nat)
    {m n : Machine} (board : ScalarBoard m) (state : StateAgrees m u)
    (bd : ScalarBoard n) (initial : StateAgrees n v)
    (areas : buffers s size = buffers t size) (stack : localStack s = localStack t)
    (link : u.reg 1#5 = v.reg 1#5) :
    ∃ es x y i j , es.length ≤ encodeBound ∧
      Encoded a env tick board state es i x ∧
      Encoded b other tick bd initial es j y := by
  have same : Crypto.BlsG1Compress.RISCV64.SamePublic u v := by
    refine ⟨a.call.stack.trans (stack.trans b.call.stack.symm),?_,?_,link⟩
    · exact a.args.point.trans ((congrArg (fun z => z.point.base) areas).trans b.args.point.symm)
    · exact a.args.output.trans ((congrArg (·.dest) areas).trans b.args.output.symm)
  obtain ⟨e,f,_,_,_,_,_,_,eq,left,right⟩ := Crypto.BlsG1Compress.RISCV64.complete_pair
    (Crypto.BlsG1Compress.RISCV64.clip a.caller) (Crypto.BlsG1Compress.RISCV64.clip b.caller)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩
  obtain ⟨i,x,l⟩ := a.emit env tick board state left
  obtain ⟨j,y,r⟩ := b.emit other tick bd initial right
  rw [← eq] at r
  exact ⟨e.all,x,y,i,j,left.bound,l,r⟩

#print axioms encode_pair

end Crypto.Kzg.BlobToKzgCommitment.RISCV64
