import Proofs.KzgVerifyBlobKzgProofBatch.Coordinates
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcCall
import Proofs.KzgVerifyBlobKzgProofBatch.X86HashPair
import Proofs.KzgVerifyBlobKzgProofBatch.X86EvalPair

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (Form observes supported supported_form eventsFor Ready word_linear)
open Crypto.ChaCha20.X86_64 (execute)

open Block (family replay_sequence)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

structure Frame (l : Layout) (s : Cpu) : Prop where
  row : index s = BitVec.ofNat 64 l.row.index
  blobs : s.regs.get .rbp = l.row.input.base
  keys : s.regs.get .r12 = l.commitments.base
  scratch : s.regs.get .r14 = l.row.poly.base
  challenges : s.mem.readSize .q (s.regs.get .rsp + 16#64) = l.row.zs.base
  values : s.mem.readSize .q (s.regs.get .rsp + 24#64) = l.row.ys.base

theorem Frame.buffer {l : Layout} {s : Cpu} (h : Frame l s) :
    arg2 s = l.row.temp.base := by
  rw [arg2,h.scratch,BlobRow.temp_base]

theorem challenge (adx : Bool) {p : Placement} (base : Val) (s : Cpu) (rights : Authority)
    (placed : p ∈ Calls.profiles adx) (pc : s.rip = base + BitVec.ofNat 64 (offset false))
    (image : loaded (Calls.bytes adx p) base s) (text : CodeAuthority (Calls.bytes adx p) base rights)
    (live : s.ms = none) (ready : Ready rights s (ops false))
    (can : canonical (target p (call false) base) = true)
    (push : PermittedAccesses rights (execute (ops false) s) (Calls.call p (call false)) (Calls.callPush s)) {l : Layout} (h : Frame l s) :
    let t := launch false p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog false p s) t ∧
    t.rip = target p (call false) base ∧ PointArgs.sp t = PointArgs.sp s - 8#64 ∧
    Hash.Args l (s.regs.get .rsp - 8#64) t ∧
    t.mem = (s.mem.writeSize .q (l.row.temp.base) (capacity false)).writeSize .q (PointArgs.sp s - 8#64)
      (link 5 (call false) base) ∧ t.ms = none := by
  obtain ⟨path,pos,sp,a0,a1,a2,a3,mem,alive⟩ := run false adx base s rights placed pc image text live ready can push
  rw [h.buffer] at mem a2
  refine ⟨path,pos,sp,?_,mem,alive⟩
  refine ⟨sp,?_,?_,a2,?_⟩
  · rw [a0,arg0,if_neg (by decide),h.row,h.blobs,BitVec.add_comm]
    exact l.row.source_base
  · rw [a1,arg1,if_neg (by decide),h.row,h.keys]
    exact (l.row.point l.commitments false).source_base
  · rw [a3,arg3,if_neg (by decide),h.row,h.challenges,BitVec.add_comm]
    exact l.row.z_base

theorem evaluate (adx : Bool) {p : Placement} (base : Val) (s : Cpu) (rights : Authority)
    (placed : p ∈ Calls.profiles adx) (pc : s.rip = base + BitVec.ofNat 64 (offset true))
    (image : loaded (Calls.bytes adx p) base s) (text : CodeAuthority (Calls.bytes adx p) base rights)
    (live : s.ms = none) (ready : Ready rights s (ops true))
    (can : canonical (target p (call true) base) = true)
    (push : PermittedAccesses rights (execute (ops true) s) (Calls.call p (call true)) (Calls.callPush s)) {l : Layout} (h : Frame l s) :
    let t := launch true p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog true p s) t ∧
    t.rip = target p (call true) base ∧ PointArgs.sp t = PointArgs.sp s - 8#64 ∧
    Evaluate.X86_64.request t = l.row.evaluation ∧
    t.mem = (s.mem.writeSize .q (l.row.temp.base) (capacity true)).writeSize .q (PointArgs.sp s - 8#64)
      (link 5 (call true) base) ∧ t.ms = none := by
  obtain ⟨path,pos,sp,a0,a1,a2,a3,mem,alive⟩ := run true adx base s rights placed pc image text live ready can push
  rw [h.buffer] at mem a2
  refine ⟨path,pos,sp,?_,mem,alive⟩
  unfold Evaluate.X86_64.request BlobRow.evaluation
  rw [a0,a1,a2,a3]
  simp only [arg0,arg1,arg3,if_true,h.row,h.challenges,h.scratch,h.values]
  rw [BitVec.add_comm _ l.row.zs.base,BitVec.add_comm _ l.row.ys.base,BlobRow.z_base,BlobRow.y_base]

#print axioms Frame.buffer
#print axioms challenge
#print axioms evaluate
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
