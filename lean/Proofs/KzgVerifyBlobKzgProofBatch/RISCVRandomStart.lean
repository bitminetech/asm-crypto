import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomCall
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations)
open PointArgs (Path)

open Crypto.Baseline (Region)
open Transcript (work digest randomSlot random_base)

def source (r : Region) (n : Nat) (reduce : Bool) :=
  if reduce then digest r n else work r n
def destination (r : Region) (n : Nat) (reduce : Bool) :=
  if reduce then randomSlot r else digest r n

structure Start (reduce : Bool) (r : Region) (n : Nat) (p : Placement) (base : BitVec 64) (s : CPU) : Prop where
  buffer : reduce = false → s.mem.read64 (s.reg 2 + 24) = (work r n).base
  cursor : s.reg 24 = (digest r n).base
  scratch : reduce = true → s.reg 21 = r.base + 8#64
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset reduce)
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s
  read : (Access.read (s.reg 2 + 24) .double).permitted s.mem = true

variable {reduce : Bool} {r : Region} {n : Nat} {p : Placement} {base : BitVec 64} {s t : CPU}

theorem Start.trace (h : Start reduce r n p base s) (g : Start reduce r n p base t) (stack : s.reg 2 = t.reg 2) :
    log reduce s = log reduce t := by
  have pc := h.pc.trans g.pc.symm
  have eq (u : CPU) : log reduce u = Crypto.Poly1305.RISCV64.observations (ops reduce) u ++
      [[Access.fetch (u.pc + BitVec.ofNat 64 (size reduce)) 4]] := by cases reduce <;> rfl
  rw [eq,eq,same_trace _ _ _ pc stack,pc]

theorem Start.args (h : Start reduce r n p base s) :
    arg0 reduce s = (source r n reduce).base ∧ arg1 reduce s = (destination r n reduce).base := by
  constructor
  · cases reduce <;> simp only [arg0,source,Bool.false_eq_true,if_true,if_false]
    · exact h.buffer rfl
    · exact h.cursor
  · cases reduce <;> simp only [arg1,destination,Bool.false_eq_true,if_true,if_false]
    · exact h.cursor
    · exact (congrArg (· + 524288#64) (h.scratch rfl)).trans (random_base r)

theorem Start.enter (h : Start reduce r n p base s) :
    let u := launch reduce p base s
    Path p base s (log reduce s) u ∧
    u.pc = target p (call reduce) base ∧ u.reg 1 = link 4 (call reduce) base ∧
    u.reg 10 = (source r n reduce).base ∧
    u.reg 11 = (destination r n reduce).base ∧
    u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,inp,out,sp,mem⟩ := run reduce base s h.profile h.pc h.code h.entry h.read
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2,sp,mem⟩
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs
