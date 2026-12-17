import Proofs.BlsG2Uncompress.X86HeaderTail

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}

open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory pushedMemory)

structure CallerABI (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  returnPC : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  live : t.ms = none

theorem Started.link (h : Started fast base a s) (live : a.ms = none) :
    s.mem.readSize .q (a.regs.get .rsp) = a.mem.readSize .q (a.regs.get .rsp) := by
  rw [h.memory, ← (capture_effect a live).memory]
  apply capture_read_size a live _ 8
  intro j small
  unfold savedBase
  have address (p x : Val) : p + x - (p - 48#64) = x + 48#64 := by bv_omega
  rw [address, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Started.abi (h : Started fast base a s) (live : a.ms = none)
    (restore : Restored (s.regs.get .rsp) t)
    (stack : t.regs.get .rsp = s.regs.get .rsp + 408#64 + 48#64 + 8#64)
    (done : t.ms = none)
    (memory : ∀ i ≤ 6, t.mem.readSize .q (savedBase a + BitVec.ofNat 64 (8 * i)) =
      s.mem.readSize .q (savedBase a + BitVec.ofNat 64 (8 * i))) :
    CallerABI a t := by
  have saved : s.regs.get .rsp + 408#64 = savedBase a := by rw [h.stack]; unfold savedBase; bv_omega
  have back : savedBase a + 48#64 = a.regs.get .rsp := by unfold savedBase; bv_omega
  refine ⟨by rw [stack, saved, back], ?_, ?_, done⟩
  · have keep : t.mem.readSize .q (savedBase a + 48#64) = s.mem.readSize .q (savedBase a + 48#64) :=
      memory 6 (by decide)
    rw [restore.pc, saved, keep, back, h.link live]
  · intro i
    rw [restore.saved, saved, memory _ (by omega), h.memory]
    have word := frame_saved_word .key a i
    rw [frame_saved_memory] at word
    exact word

theorem Rejected.abi (bad : Rejected s t) (h : Started fast base a s) (live : a.ms = none) :
    CallerABI a t :=
  h.abi live bad.restored bad.stack bad.live (by intro i _; rw [bad.memory])

#print axioms Started.link
#print axioms Started.abi
#print axioms Rejected.abi

end Crypto.BlsG2Uncompress.X86_64
