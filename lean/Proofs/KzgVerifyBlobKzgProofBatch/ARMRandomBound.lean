import Proofs.ARM64.ImportedSerialContract
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Transcript (work request digest Message)
open NativeHash (Log Run Resources stackArea)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open RandomArgs (Start)
variable {ctx : Context} {r : Region} {n : Nat} {a : Batch} {s t u z : State} {v : Input}
  {l k : Log}

open Crypto.ARM64.Imported
open NativeHash (Hash same_trace)
open Crypto.ARM64.SHA (Event)
-- Every return trace admitted at this public register tuple is identical.
-- Defined independently of the KZG result, caller trace and chosen environment.
private def Admits (base sp data dest link : Address) (len n : Nat) : Prop :=
  ∃ s t args auth events, Hash base s t args auth events ∧
    s.sp = sp ∧ s.readReg64 .x0 = data ∧ s.readReg64 .x1 = dest ∧
    s.readReg64 .lr = link ∧ args.bytes.size = len ∧ args.offset = 24 ∧ events.length = n

open Classical in
noncomputable def budget (base sp data dest link : Address) (len : Nat) : Nat :=
  if h : ∃ n, Admits base sp data dest link len n then h.choose else 0

theorem count {base sp data dest link : Address} {s t : Arm64.State}
    {args : Crypto.Reference.ByteList} {len : Nat}
    {auth : Authority} {events : List Event} (h : Hash base s t args auth events)
    (stack : s.sp = sp) (input : s.readReg64 .x0 = data) (output : s.readReg64 .x1 = dest)
    (ret : s.readReg64 .lr = link) (size : args.bytes.size = len) (off : args.offset = 24) : events.length = budget base sp data dest link len := by
  have existsCount : ∃ n, Admits base sp data dest link len n :=
    ⟨_, s, t, args, auth, events, h, stack, input, output, ret, size, off, rfl⟩
  rw [budget, dif_pos existsCount]
  obtain ⟨_, _, _, _, _, other, a, b, c, d, l, o, n⟩ := existsCount.choose_spec
  exact (congrArg List.length (same_trace h other (size.trans l.symm) (off.trans o.symm) (stack.trans a.symm) (input.trans b.symm)
    (output.trans c.symm) (ret.trans d.symm))).trans n

#print axioms count

noncomputable def bound (ctx : Context) (sp : Address) (r : Region) (n : Nat) :=
  if fast ctx then budget (target ctx) sp (work r n).base (digest r n).base (link ctx) (32+160*n)
  else 512 + 4000 * (((32+160*n)+8)/64+1)

theorem Complete.bound {h : Site ctx r v.blobs.size a s} {headLog : Events}
    (done : Complete (v := v) h headLog l u) (msg : Message r v.blobs.size a) :
    l.length ≤ HashStage.bound ctx (s.sp) r v.blobs.size := by
  cases done.hash with
  | scalar slow ran =>
    simp only [HashStage.bound,slow,Bool.false_eq_true,if_false]
    rw [serial_observed_length _ _ _ _ ran.trace]
    have len : (request a).bytes.size < 2^64 := by have := msg.limit;omega
    have limit := whole_call_code_bound (BitVec.ofNat 64 (request a).bytes.size)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt len,msg.bytes] at limit
    rw [msg.bytes]
    exact limit
  | hardware quick ran =>
    obtain ⟨_,_,ret,src,dst,stack,_⟩ := h.start.enter
    simp only [HashStage.bound,quick,if_true,List.length_map]
    exact le_of_eq (HashStage.count ran stack src dst ret msg.bytes rfl)

#print axioms Complete.bound
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage
