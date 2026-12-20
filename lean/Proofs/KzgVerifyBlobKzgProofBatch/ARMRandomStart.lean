import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomCall
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Baseline (Region)
open Transcript (work digest randomSlot random_base)

def source (r : Region) (n : Nat) (reduce : Bool) :=
  if reduce then digest r n else work r n
def destination (r : Region) (n : Nat) (reduce : Bool) :=
  if reduce then randomSlot r else digest r n

structure Start (reduce : Bool) (r : Region) (n : Nat) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  buffer : reduce = false → s.readReg64 .x27 = (work r n).base
  cursor : s.readReg64 .x28 = (digest r n).base
  scratch : reduce = true → s.readReg64 .x23 = r.base + 8#64
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset reduce)
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running

variable {reduce : Bool} {r : Region} {n : Nat} {p : Placement} {base : BitVec 64} {s t : State}

theorem Start.trace (h : Start reduce r n p base s) (g : Start reduce r n p base t)
    (stack : s.sp = t.sp) :
    log reduce p base s = log reduce p base t := by
  rw [log,log,same_trace reduce s t (h.pc.trans g.pc.symm) stack,stack]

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
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log reduce p base s) u ∧
    u.pc = target p (call reduce) base ∧ u.readReg64 .lr = link 4 (call reduce) base ∧
    u.readReg64 .x0 = (source r n reduce).base ∧
    u.readReg64 .x1 = (destination r n reduce).base ∧
    u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = .Running := by
  obtain ⟨path,pos,ret,inp,out,sp,mem,live⟩ := run reduce base s h.profile h.pc h.code h.live
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2,sp,mem,live⟩
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs
