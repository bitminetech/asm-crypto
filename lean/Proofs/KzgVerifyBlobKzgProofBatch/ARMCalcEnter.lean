import Proofs.KzgVerifyBlobKzgProofBatch.Coordinates
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHashPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEvalPair

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

structure Frame (l : Layout) (s : State) : Prop where
  row : s.readReg64 .x26 = BitVec.ofNat 64 l.row.index
  blobs : s.readReg64 .x20 = l.row.input.base
  keys : s.readReg64 .x21 = l.commitments.base
  scratch : s.readReg64 .x23 = l.row.poly.base
  challenges : s.mem.read64 (s.sp+16#64) = l.row.zs.base
  values : s.mem.read64 (s.sp+24#64) = l.row.ys.base

theorem Frame.buffer {l : Layout} {s : State} (h : Frame l s) :
    arg2 s = l.row.temp.base := by
  rw [arg2,h.scratch,BlobRow.temp_base]

theorem challenge {p : Placement} (base : BitVec 64) (s : State)
    (profile : p ∈ arm64ShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset false))
    (code : (Calls.program p base).CodeLoaded s.mem) (live : s.status = .Running)
    (read : Granted false s) (literal : Literal false (middle false s))
    (write : s.mem.canWrite (arg2 s) 8 = true)
    (after : (Calls.program p base).CodeLoaded (s.mem.write64 (arg2 s) (capacity false))) {l : Layout} (h : Frame l s) :
    let t := launch false p base s
    Path false p base s (decodedEvents (headOps false) s) (event false (middle false s))
      ([⟨s.pc+28#64,s.pc+32#64,s.sp,s.sp,[⟨true,arg2 s,8⟩]⟩] ++ Calls.callLog p (call false) base s.sp) t ∧
    t.pc = target p (call false) base ∧ t.readReg64 .lr = link 4 (call false) base ∧
    Hash.Args l (s.sp) t ∧
    t.sp = s.sp ∧ t.mem = s.mem.write64 (l.row.temp.base) (capacity false) ∧
    t.status = .Running := by
  obtain ⟨path,pos,lr,a0,a1,a2,a3,sp,mem,alive⟩ := run false base s profile pc code live read literal write after
  rw [h.buffer] at mem a2
  refine ⟨path,pos,lr,?_,sp,mem,alive⟩
  refine ⟨sp,?_,?_,a2,?_⟩
  · rw [a0,arg0,if_neg (by decide),h.blobs,h.row]
    exact l.row.source_base
  · rw [a1,arg1,if_neg (by decide),h.row,h.keys]
    exact (l.row.point l.commitments false).source_base
  · rw [a3,arg3,if_neg (by decide),h.row,h.challenges]
    exact l.row.z_base

theorem evaluate {p : Placement} (base : BitVec 64) (s : State)
    (profile : p ∈ arm64ShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset true))
    (code : (Calls.program p base).CodeLoaded s.mem) (live : s.status = .Running)
    (read : Granted true s) (literal : Literal true (middle true s))
    (write : s.mem.canWrite (arg2 s) 8 = true)
    (after : (Calls.program p base).CodeLoaded (s.mem.write64 (arg2 s) (capacity true))) {l : Layout} (h : Frame l s) :
    let t := launch true p base s
    Path true p base s (decodedEvents (headOps true) s) (event true (middle true s))
      ([⟨s.pc+28#64,s.pc+32#64,s.sp,s.sp,[⟨true,arg2 s,8⟩]⟩] ++ Calls.callLog p (call true) base s.sp) t ∧
    t.pc = target p (call true) base ∧ t.readReg64 .lr = link 4 (call true) base ∧
    Evaluate.ARM64.request t = l.row.evaluation ∧
    t.sp = s.sp ∧ t.mem = s.mem.write64 (l.row.temp.base) (capacity true) ∧
    t.status = .Running := by
  obtain ⟨path,pos,lr,a0,a1,a2,a3,sp,mem,alive⟩ := run true base s profile pc code live read literal write after
  rw [h.buffer] at mem a2
  refine ⟨path,pos,lr,?_,sp,mem,alive⟩
  unfold Evaluate.ARM64.request BlobRow.evaluation
  rw [a0,a1,a2,a3]
  simp only [arg0,arg1,arg3,if_true,h.challenges,h.row,h.scratch,h.values]
  rw [BlobRow.z_base,BlobRow.y_base]

#print axioms Frame.buffer
#print axioms challenge
#print axioms evaluate
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
