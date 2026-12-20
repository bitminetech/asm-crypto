import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptEncode

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

open Transcript (source scalar scalar_base record)

structure Start (y : Bool) (l : BlobRow) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  idx : s.readReg64 .x26 = BitVec.ofNat 64 l.index
  array : s.mem.read64 (s.sp+slot y) = (if y then l.ys else l.zs).base
  cursor : s.readReg64 .x28 = (record l.scratch l.count l.index).base
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset y)
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running
  read : Granted y s

variable {y : Bool} {l : BlobRow} {p : Placement} {base : BitVec 64} {s t : State}

theorem Start.trace (h : Start y l p base s) (g : Start y l p base t)
    (stack : s.sp = t.sp) :
    log y p base s = log y p base t := by
  rw [log,log,same_trace y s t h.read g.read (h.pc.trans g.pc.symm) stack,stack]

theorem Start.enter (h : Start y l p base s) :
    let u := launch y p base s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log y p base s) u ∧
    u.pc = Serializer.target base ∧ u.readReg64 .lr = Serializer.link base y ∧
    u.readReg64 .x0 = (source l.scratch l.count l.index y).base ∧
    u.readReg64 .x1 = (scalar l.scratch l.count l.index y).base ∧
    u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = .Running := by
  obtain ⟨path,pos,ret,inp,out,sp,mem,live⟩ := run y base s h.profile h.pc h.code h.live h.read
  rw [arg0,h.idx,h.array] at inp
  rw [arg1,h.cursor,scalar_base] at out
  refine ⟨path,?_,?_,?_,out,sp,mem,live⟩
  · rw [pos,Serializer.target,BitVec.sub_eq_add_neg];rfl
  · rw [ret];cases y <;> rfl
  · rw [inp];cases y
    · exact l.z_base
    · exact l.y_base

#print axioms Start.trace
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
