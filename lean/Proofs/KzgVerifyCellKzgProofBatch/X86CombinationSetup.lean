import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationChild
import Proofs.KzgVerifyCellKzgProofBatch.LinearStack
import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationLaunch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {k : Linear} {s t : Cpu} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.X86_64 (request Rom)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Linear (Filled Header)
open Crypto.X86_64 (byteView_write64)

def header (k : Linear) (l : Layout) (v : Input) (a : Values) (_s : Cpu) : Header :=
  Linear.native k l v a.points.size

structure Setup (c : Context) (k : Linear) (l : Layout) (v : Input) (a : Values)
    (u s : Cpu) : Prop where
  start : Start c k s
  space : l.Space v (stack u)
  sp : s.regs.get .rsp = (stack u).body
  pt : points s k = (k.request l v a.points.size).points
  sc : scalars s k = (k.request l v a.points.size).scalars
  dst : dest s k = (k.request l v a.points.size).result
  buf : word s 80 = (Linear.pool l v).base
  len : count s k = BitVec.ofNat 64 (Linear.count v.commitments.size a.points.size k)
  data : Linear.Data k l v a (byteView s.mem)

variable {u w : Cpu} {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args

theorem entered (s : Cpu) (c : Context) (k : Linear) (n size : Nat) :
    request (Calls.entered (call k) c.base s) n size = request s n size := by
  simp (config := {decide := true}) [request,Calls.entered,Regs.get_set_ne]

theorem Setup.request_eq (h : Setup c k l v a u s) :
    request (launch c k s) (Linear.count v.commitments.size a.points.size k) (header k l v a s).size =
      (header k l v a s).request k l v a.points.size := by
  obtain ⟨_,_,r0,r1,r2,r3,r4,_⟩ := effect k s h.start.live
  rw [launch,entered,request,r0,r1,r2,r3,r4,h.pt,h.sc,h.dst,h.buf,Linear.native_base k l v a.points.size]
  rfl

theorem Setup.memory (h : Setup c k l v a u s) :
    (byteView (args k s).mem) =
      Linear.write l v (Linear.count v.commitments.size a.points.size k) (byteView s.mem) := by
  obtain ⟨_,_,_,_,_,_,_,mem⟩ := effect k s h.start.live
  rw [mem,h.buf,h.len,byteView_write64,byteView_write64]
  exact Linear.write_eq _ _ _ _

theorem Setup.frame (h : Setup c k l v a u s) :
    Layout.StackOnly (stack u) (byteView (args k s).mem) (byteView (launch c k s).mem) := by
  have fit := h.space.room
  have valid : (stack u).returnSlot.Valid := by
    rw [← Crypto.BlsMillerLoop.Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Crypto.BlsMillerLoop.Stack.valid fit)
      (by change 3688 + 8 ≤ 3944; decide)
  simp only [launch,Calls.entered,(effect k s h.start.live).1.1,h.sp,byteView_write64]
  exact Layout.StackOnly.of_region valid (Crypto.BlsMillerLoop.Stack.link_in fit)
    (fun q away => Crypto.ARM64.Imported.write64_cells_outside
      (byteView (args k s).mem) (stack u).child q (CellRoutine.link 5 (call k) c.base) away)

theorem Setup.filled (h : Setup c k l v a u s) (ok : Values.Valid v cs es ps a) :
    Filled k l v a (header k l v a s) (byteView (launch c k s).mem) := by
  refine Linear.Filled.stack ?_ ok h.space h.frame
  rw [h.memory]
  exact h.data.written ok h.space.valid

theorem Setup.room (_h : Setup c k l v a u s) (_ok : Values.Valid v cs es ps a) :
    37160 + 32*Linear.count v.commitments.size a.points.size k ≤ (header k l v a s).size :=
  Nat.le_refl _

#print axioms entered
#print axioms Setup.request_eq
#print axioms Setup.memory
#print axioms Setup.frame
#print axioms Setup.filled
#print axioms Setup.room
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
