import Proofs.Secp256k1Verify.X86DecodeStart

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)

structure Decoded (base : BitVec 64) (a : Authority) (s : Cpu) (events : List Crypto.X86_64.Event) (t : Cpu) : Prop where
  start : DecodeStart base a s
  run : LinkedReplay (LiftX.X86_64.family (liftBase base)) a (liftStart s) events t
  finish : ∃ u, LiftX.X86_64.Result (liftBase base) (liftStart s) u ∧ LiftX.X86_64.Returned (liftStart s) u t
  cost : events.length ≤ LiftX.X86_64.stepBound

attribute [local irreducible] liftStart entrance initialKey
variable {base a s t}

theorem DecodeStart.paired {b} (h : DecodeStart base a s) (g : DecodeStart base b t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (key : initialKey s = initialKey t) :
    ∃ u v tr, Decoded base a s tr u ∧ Decoded base b t tr v := by
  have same := h.public g stack input key
  obtain ⟨u,p,runA,obsA,f⟩ := h.child.body
  obtain ⟨v,q,runB,obsB,j⟩ := g.child.body
  obtain ⟨endA,retA⟩ := h.child.exit_path runA f
  obtain ⟨endB,retB⟩ := g.child.exit_path runB j
  have trace := LiftX.X86_64.Observed.public_trace h.child g.child same obsA obsB
  have last := LiftX.X86_64.leave_public h.child g.child same runA runB f j
  refine ⟨_,runOps LiftX.X86_64.leave v,_,⟨h,runA.append endA,⟨u,f,retA⟩,?_⟩,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add obsA.bound (Nat.le_of_eq (LiftX.X86_64.parent_trace_length LiftX.X86_64.leave u))
  · rw [trace,last]
    refine ⟨g,runB.append endB,⟨v,j,retB⟩,?_⟩
    rw [List.length_append]
    exact Nat.add_le_add obsB.bound (Nat.le_of_eq (LiftX.X86_64.parent_trace_length LiftX.X86_64.leave v))

end Crypto.Secp256k1.Verify.X86_64
