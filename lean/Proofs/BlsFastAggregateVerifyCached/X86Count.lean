import Proofs.BlsFastAggregateVerifyCached.X86Latch
import Proofs.BlsFastAggregateVerifyCached.LatchTarget

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.BlsPairingCheck (read_stored keep_word outside_store)
open Crypto.X86_64 (byteView_write64 byteView_read64)

variable (h : Launch l msg dst base fast auth a) (v : Space l (stack a) msg dst)
  (r : Resident l msg a n (j+1) s)

include r in
theorem Resident.remaining : Shift.remaining s = BitVec.ofNat 64 j := by
  rw [Shift.remaining,counter,byteView_read64,r.sp]
  exact (congrArg (· - 1#64) r.spills.remaining).trans (subtract_one j)

include r in
theorem Resident.decrement :
    memory (latched s) = (memory s).write64 (word a 312) (BitVec.ofNat 64 j) := by
  unfold memory
  change byteView (s.mem.writeSize .q _ _) = _
  rw [byteView_write64,r.sp,r.remaining]
  rfl

include h r in
theorem Resident.lower_spills : Spills l msg a j (memory (latched s)) := by
  rw [r.decrement]
  constructor
  · rw [h.slot_same _ 288 312 (by decide) (by decide)];exact r.spills.message
  · rw [h.slot_same _ 296 312 (by decide) (by decide)];exact r.spills.signature
  · rw [h.slot_same _ 304 312 (by decide) (by decide)];exact r.spills.output
  · rw [read_stored]

include r v in
theorem Resident.local_count : Local (stack a) 320 (memory s) (memory (latched s)) := by
  rw [r.decrement]
  exact (Local.refl _ _ _).put v (by change 320 ≤ 376;decide) (off := 312) (by decide) _

include r v in
theorem Resident.save_count :
    Unchanged (memory s) (memory (latched s)) (Crypto.HMACSHA256.stackRegion (a.regs.get .rsp) 48) := by
  have keep := (r.local_count v).saved v (start := 328) (size := 48) (by change 376 ≤ 376;decide) (by decide)
  unfold Stack.localFrame at keep
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ 328 _ (by change 328 ≤ 376;decide)] at keep
  exact keep

include h r in
theorem Resident.latch : Resident l msg a n j (latched s) :=
  ⟨⟨r.regs.key,r.regs.cursor,r.regs.cache,r.regs.work⟩,r.sp,fun p hit => (r.save_count h.entry.inputs p hit).trans (r.saved p hit),
    r.live,r.lower_spills h,r.direction⟩

include r h in
theorem Resident.lower_sum (data : SumState l (stack a) (memory a) keys c point (memory s)) :
    SumState l (stack a) (memory a) keys c point (memory (latched s)) := by
  have v := h.entry.inputs
  have f := (r.local_count v).frame (by change 320 ≤ 376;decide) v.room
  refine ⟨?_,f.preserved v data.table,(f.output v).trans data.zero,data.effect.trans (f.effect l)⟩
  rw [r.decrement]
  have sep := regionSlices_disjoint _ 0 144 312 8 v.local_valid (by decide) (by change 320 ≤ 376;decide)
  change (⟨(stack a).body+0#64,144⟩ : Region).Disjoint _ at sep
  rw [BitVec.add_zero] at sep
  exact (BlsAggregateKeys.point_agrees _ _ _ v.acc
    (fun p hit => outside_store _ _ (h.slot_valid 312 (by decide)) p (fun w => sep p ⟨hit,w⟩))).trans data.acc

#print axioms Resident.remaining
#print axioms Resident.decrement
#print axioms Resident.lower_spills
#print axioms Resident.local_count
#print axioms Resident.save_count
#print axioms Resident.latch
#print axioms Resident.lower_sum

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
