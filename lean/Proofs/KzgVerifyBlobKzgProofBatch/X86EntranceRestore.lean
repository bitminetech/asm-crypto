import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceEntry

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_word frame_saved_outside savedBase)
open Crypto.X86_64 (savedReg byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure Restoration (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : u.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : u.ms = none
  mem : u.mem = pushedMemory s 6
  regs : ∀ j : Fin 6, u.regs.get (savedReg j) = s.regs.get (savedReg j)

theorem savedLink (s : Cpu) :
    (pushedMemory s 6).readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro j
  let q := s.regs.get .rsp + BitVec.ofNat 64 j.val
  change some (none,(pushedMemory s 6).read q) = some (none,s.mem.read q)
  have eq : s.regs.get .rsp + BitVec.ofNat 64 j.val - savedBase s =
      BitVec.ofNat 64 (48 + j.val) := by
    unfold savedBase
    rw [BitVec.ofNat_add]
    bv_omega
  have bound : 48 ≤ (q - savedBase s).toNat := by
    unfold q
    rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have word := frame_saved_outside .entry s q bound
  rw [frame_saved_memory] at word
  rw [word]

theorem Save.restore {ctx : Context} {s u : Cpu} (h : Save ctx s)
    (ret : Restored (cpu .save s) u) : Restoration s u := by
  obtain ⟨short,i,done,args,ram⟩ := ret
  have arg := args.trans h.preserves.args
  have mem := ram.trans h.preserves.mem
  have sp : i.regs.get .rsp = s.regs.get .rsp - 48#64 - 104#64 := congrArg Snapshot.stack arg
  refine ⟨?_,?_,done.live,done.mem.trans mem,?_⟩
  · rw [done.stack,sp,BitVec.sub_add_cancel]
    exact (show ∀ a : BitVec 64, a - 48#64 + 56#64 = a + 8#64 from fun a => by bv_omega) _
  · rw [done.pc,sp,BitVec.sub_add_cancel,BitVec.sub_add_cancel,mem,savedLink]
  · intro j
    rw [done.saved,sp,BitVec.sub_add_cancel,mem,← frame_saved_memory .entry]
    exact frame_saved_word .entry s j

#print axioms savedLink
#print axioms Save.restore
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
