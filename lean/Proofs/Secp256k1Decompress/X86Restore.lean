import Proofs.Secp256k1Decompress.X86Result

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 510000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad (read_word_on)

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset returnSlots return_run restoredState
  restored_stack_and_link restored_register restored_status restored_live frame_saved_word frame_saved_memory)
structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : (inputBuffer s).base = (inputBuffer t).base
  output : (outputBuffer s).base = (outputBuffer t).base
  bytes : inputBytes s = inputBytes t
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem SamePublic.local_eq {s t : Cpu} (same : SamePublic s t) :
    (localsArea s).base = (localsArea t).base := by
  rw [local_base,local_base,same.stack]

structure Returned (initial body out : Cpu) : Prop where
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  restored : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  memory : out.mem = body.mem
  status : out.regs.get .rax = body.regs.get .rax
  live : out.ms = none


theorem Invocation.restore {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s)
    {u : Cpu} (d : Result base s u) : Returned s u (execute leave u) := by
  have linkAt : u.regs.get .rsp + 168#64 + 48#64 = s.regs.get .rsp := by
    rw [d.stack,local_base]; bv_omega
  have link : u.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    have same (p : Val) (h : (returnBuffer s).Contains p) :
        (byteView u.mem).cells p = (byteView s.mem).cells p :=
      d.unchanged p (fun q => c.stackReturn p ⟨q,h⟩) (fun q => c.outputReturn p ⟨q,h⟩)
    have eq := read_word_on c.returns.extent same 0 (by decide : 0 + 8 ≤ 8)
    rw [byteView_read64,byteView_read64]
    simpa only [returnBuffer,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using eq
  have target : canonical (u.mem.readSize .q (u.regs.get .rsp + 168#64 + 48#64)) = true := by
    rw [linkAt,link]; exact c.returnCanonical
  rw [show execute leave u = restoredState u 168#64 7 from return_run u 168#64 7 d.live target]
  obtain ⟨stack,pc,memory⟩ := restored_stack_and_link u 168#64 7
  refine ⟨?_,?_,?_,memory,restored_status _ _ _,(restored_live _ _ _).trans d.live⟩
  · rw [stack,d.stack,local_base]; bv_omega
  · rw [pc,linkAt,link]
  · intro i
    rw [restored_register]
    have addr : u.regs.get .rsp + 168#64 = savedBase s := by
      rw [d.stack,local_base,savedBase]; bv_omega
    have bound : ∀ j : Fin 6, savedOffset j + 8 ≤ 48 := by decide +kernel
    have eq := read_word_on c.saved_valid d.spills _ (bound i)
    rw [saved_base] at eq
    rw [addr,savedBase]
    unfold savedOffset at eq
    rw [byteView_read64,eq,c.saved.memory,← byteView_read64]
    have known := frame_saved_word .entry s i
    rw [frame_saved_memory] at known
    exact known

end Crypto.Secp256k1.Decompress.X86_64
