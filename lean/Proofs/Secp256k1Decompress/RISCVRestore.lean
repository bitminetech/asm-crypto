import Proofs.Secp256k1Decompress.RISCVResult

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 510000

open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.PointLoad (read_word_on)

open Crypto.Poly1305.RISCV64 (callerLeave caller_return_slot caller_return_pc caller_return_memory
  caller_return_stack caller_enter_saved frameSlotAddress savedOffset execute_keeps_register)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index aligned_link)

theorem leave_eq : leave = callerLeave 160 := by decide +kernel

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2 = t.reg 2
  input : (inputBuffer s).base = (inputBuffer t).base
  output : (outputBuffer s).base = (outputBuffer t).base
  bytes : inputBytes s = inputBytes t
  link : s.reg 1 = t.reg 1

theorem SamePublic.local_eq {s t : CPU} (same : SamePublic s t) :
    (localsArea s).base = (localsArea t).base := by
  rw [local_base,local_base,same.stack]

structure Returned (initial body out : CPU) : Prop where
  stack : out.reg 2 = initial.reg 2
  pc : out.pc = initial.reg 1
  restored : ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register
  memory : out.mem = body.mem
  status : out.reg 10 = body.reg 10


theorem Invocation.restore {base : Addr} {s : CPU} (c : Invocation base s)
    {u : CPU} (d : Result base s u) : Returned s u (execute leave u) := by
  have stack : u.reg 2#5 + BitVec.ofNat 64 160 = (savedArea s).base := by
    have eq : u.reg 2#5 = (localsArea s).base := d.stack
    rw [eq,local_base,saved_base]
    change s.reg 2 - 272#64 + 160#64 = _
    bv_omega
  have saved (i : Fin 13) : u.mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
    have fit : 8 * i.val + 8 ≤ (savedArea s).bytes := by change 8 * i.val + 8 ≤ 112; omega
    rw [read_word_on c.saved_valid d.spills _ fit,saved_base,opened,enter_eq]
    exact caller_enter_saved s 160 i
  rw [leave_eq]
  refine ⟨?_,?_,?_,caller_return_memory _ _,execute_keeps_register _ _ _ (by decide +kernel)⟩
  · have eq := caller_return_stack 160 u
    change (execute (callerLeave 160) u).reg 2 = u.reg 2 + 272#64 at eq
    rw [eq,d.stack,local_base,BitVec.sub_add_cancel]
  · rw [caller_return_pc,stack]
    have link : u.mem.read64 (savedArea s).base = s.reg 1 := by
      have h := saved 0
      simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 13).val) = 0#64 from rfl,BitVec.add_zero,
        show (frameSlot (0 : Fin 13).val).register = 1 from rfl] using h
    rw [link]
    exact aligned_link _ c.returnAligned
  · intro i
    have checked : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots ∧ (frameSlot j.val).index = j.val := by decide +kernel
    rw [caller_return_slot _ _ _ (checked i).1,frameSlotAddress,savedOffset,(checked i).2,
      BitVec.ofNat_add,← BitVec.add_assoc,stack]
    exact saved i

end Crypto.Secp256k1.Decompress.RISCV64
