import Proofs.Secp256k1PointMul.RISCVNative
import Proofs.Secp256k1Sign.Spills
import Proofs.Secp256k1Sign.RISCVExitReplay

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants caller_return_stack caller_return_slot caller_return_pc caller_return_memory
  savedOffset frameSlotAddress)
open Crypto.X25519.Invert.RISCV64 (observations observations_append DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_canRead)
open Crypto.Secp256k1.PointAdd.RISCV64 (read64_granted)

set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

structure Restored (s u t : CPU) : Prop where
  status : t.reg 10 = u.reg 10
  pc : t.pc = s.reg 1
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  memory : t.mem = u.mem

def returnPath (a : Slots) := dispatch a ++ restoreCode

structure Completed (a : Slots) (s u t : CPU) : Prop where
  output : Delivered u.mem t.mem (s.reg 12) (t.reg 10) (Sign.finish a.value)
  pc : t.pc = s.reg 1
  stack : t.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

structure ReturnReady (s u : CPU) : Prop where
  stack : u.reg 2 = s.reg 2 - 1120#64
  out : u.reg 19 = s.reg 12
  kept : Spills (framed s).mem u.mem (s.reg 2 - 112#64) (u.reg 19) 104

attribute [local irreducible] runOps observations

theorem restore_result {base dst : Addr} {s u : CPU} (c : Initial base s)
    (stack : u.reg 2 = s.reg 2 - 1120#64)
    (kept : Spills (framed s).mem u.mem (s.reg 2 - 112#64) dst 104) :
    Restored s u (runOps restoreCode u) := by
  have atSaved (i : Fin 13) :
      u.mem.read64 (s.reg 2 - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
    rw [kept.read _ (by have := i.isLt; omega), framed, (save_effect s).2.2]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have address : u.reg 2 + 1008#64 = s.reg 2 - 112#64 := by rw [stack]; bv_omega
  constructor
  · rw [restore_status]
  · rw [restore_effect, caller_return_pc]
    have link : u.mem.read64 (s.reg 2 - 112#64) = s.reg 1 := by
      have z := atSaved 0
      change u.mem.read64 (s.reg 2 - 112#64 + 0#64) = s.reg 1 at z
      rwa [BitVec.add_zero] at z
    change u.mem.read64 (u.reg 2 + 1008#64) &&& ~~~(1#64) = _
    rw [address, link, c.link]
  · rw [restore_effect, caller_return_stack]
    change u.reg 2 + 1120#64 = _
    rw [stack]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have inside : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
    rw [restore_effect, caller_return_slot _ _ _ (inside i), frameSlotAddress, savedOffset,
      frameSlot_index i, BitVec.ofNat_add, ← BitVec.add_assoc]
    change u.mem.read64 (u.reg 2 + 1008#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [address, atSaved]
  · rw [restore_effect,caller_return_memory]

theorem return_effect {base s u a} (c : Initial base s) (h : AtExit a u) (r : ReturnReady s u) :
    Completed a s u (runOps (returnPath a) u) := by
  have d := dispatch_effect h
  have z := restore_result c (d.stack.trans r.stack) (r.kept.after d.result)
  rw [returnPath,run_append]
  refine ⟨?_,z.pc,z.stack,z.saved⟩
  rw [z.memory,z.status,← r.out]
  exact d.result

theorem closing_grants {base dst : Addr} {s u : CPU} (c : Initial base s)
    (stack : u.reg 2 = s.reg 2 - 1120#64) (align : (frame s).base.toNat % 8 = 0)
    (kept : Spills (framed s).mem u.mem (s.reg 2 - 112#64) dst 104) :
    DataGrants restoreCode u := by
  apply restore_grants
  intro slot inside
  have bounds : ∀ i ∈ frameSlots, i.index < 13 := by decide +kernel
  have bound := bounds slot inside
  have sp : u.reg 2#5 = (frame s).base := stack
  have saved : (frame s).base + 1008#64 = s.reg 2 - 112#64 := by
    change s.reg 2 - 1120#64 + 1008#64 = _
    bv_omega
  have grant := read64_granted s.mem (frame s) c.frameRead align (1008 + 8 * slot.index)
    (by omega) (by change 1008 + 8 * slot.index + 8 ≤ 1120; omega)
  unfold frameSlotAddress savedOffset
  rw [sp]
  simp only [BitVec.ofNat_add,← BitVec.add_assoc,saved,
    Access.permitted,Bool.and_eq_true] at grant ⊢
  refine ⟨grant.1,?_⟩
  change u.mem.canRead (s.reg 2 - 112#64 + BitVec.ofNat 64 (8 * slot.index)) 8 = true
  rw [kept.readable _ (by omega),framed,(save_effect s).2.2]
  exact writeWords_canRead _ _ _ _ _ _ grant.2

theorem return_replay {base s u a} (c : Initial base s) (h : AtExit a u) (r : ReturnReady s u)
    (pc : u.pc = base + 0x98c#64) (code : Loaded (program base) u.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base u)
    (align : (frame s).base.toNat % 8 = 0) (access : ExitAccess u) :
    Replay (program base) u (observations (returnPath a) u) (runOps (returnPath a) u) := by
  have d := dispatch_effect h
  have path := dispatch_replay h pc code exec access
  have q : (runOps (dispatch a) u).pc = base + 0xc1c#64 := by rw [d.pc,pc,BitVec.add_assoc]; rfl
  have allowed := closing_grants c (d.stack.trans r.stack) align (r.kept.after d.result)
  have last := fragment_replay (closing_checked base) q (path.keeps_code code) (path.keeps_exec (r := ()) exec) allowed
  rw [returnPath,observations_append,run_append]
  exact path.append last

theorem return_public {s t a b} (hs : AtExit a s) (ht : AtExit b t) (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) (out : s.reg 19 = t.reg 19)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    observations (returnPath a) s = observations (returnPath b) t := by
  have x := dispatch_effect hs
  have y := dispatch_effect ht
  have back := restore_public (s := runOps (dispatch a) s) (t := runOps (dispatch b) t)
    (by rw [x.pc,y.pc,pc]) (by rw [x.stack,y.stack,sp])
  rw [returnPath,returnPath,observations_append,observations_append,(dispatch_public hs ht pc sp pool out same).2,back]

private theorem return_cost (z : Slots) (s : CPU) : (observations (returnPath z) s).length ≤ 1024 := by
  rw [PointMul.RISCV64.observations_length,returnPath,dispatch]
  split <;> try split
  all_goals decide +kernel

theorem linked_return_pair {base s t u v a b}
    (c : Initial base s) (d : Initial base t) (hs : AtExit a u) (ht : AtExit b v)
    (rs : ReturnReady s u) (rt : ReturnReady t v)
    (ps : u.pc = base + 0x98c#64) (pt : v.pc = base + 0x98c#64)
    (ls : Loaded (program base) u.mem) (lt : Loaded (program base) v.mem)
    (es : CodeGrants SignImage.RISCV64.instructions base u)
    (et : CodeGrants SignImage.RISCV64.instructions base v)
    (as' : (frame s).base.toNat % 8 = 0) (at' : (frame t).base.toNat % 8 = 0)
    (vs : ExitAccess u) (vt : ExitAccess v)
    (sp : s.reg 2 = t.reg 2) (pool : u.reg 25 = v.reg 25) (out : s.reg 12 = t.reg 12)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    ∃ events, Replay (program base) u events (runOps (returnPath a) u) ∧
      Replay (program base) v events (runOps (returnPath b) v) ∧
      events.length ≤ 1024 ∧ Completed a s u (runOps (returnPath a) u) ∧ Completed b t v (runOps (returnPath b) v) := by
  have x := return_replay c hs rs ps ls es as' vs
  have y := return_replay d ht rt pt lt et at' vt
  rw [return_public hs ht (ps.trans pt.symm) (by rw [rs.stack,rt.stack,sp]) pool
    (by rw [rs.out,rt.out,out]) same] at x
  exact ⟨_,x,y,return_cost b v,return_effect c hs rs,return_effect d ht rt⟩

end Crypto.Secp256k1.Sign.RISCV64
