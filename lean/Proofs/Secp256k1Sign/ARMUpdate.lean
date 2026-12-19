import Proofs.Secp256k1Sign.ARMCopyStart

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.P256.ModAdd (Words)
open Crypto.Secp256k1.PublicKey (valid)
open EthLib.Cryptography.Secp256k1 (Fn)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open ECDH.ARM64 (Reads run_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

attribute [local irreducible] runDecoded generatorX scalarCalls

structure Committed (s t : State) (a : Slots) : Prop where
  slots : SlotsAt t.mem (t.sp) a
  full : t.readReg64 .x23 = bit64 a.full
  pc : t.pc = s.pc + 92#64
  stack : t.sp = s.sp
  live : t.status = .Running
  output : t.readReg64 .x21 = s.readReg64 .x21
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18
  outside : ∀ p, 64 ≤ (p - (s.sp + 128#64)).toNat →
    32 ≤ (p - (s.sp + 744#64)).toNat → t.mem.cells p = s.mem.cells p

theorem commit_selection {s u v w t : State} {a : Slots} {d e : Fn} {nonce : Nat} {x : Words}
    (old : SlotsAt s.mem (s.sp) a)
    (point : x.value = generatorX (operand nonce))
    (signature : (sWords s).value = scalarCalls (x.value % order) d.val e.val (operand nonce).val)
    (input : (readLimbs s.mem (s.sp + 712#64)).value = x.value)
    (p : Packed s u) (q : SelectionResult u v a.full (eligible nonce x (sWords s)))
    (start : CopyStarted v w) (copied : CopyView w t (eligible nonce x (sWords s) && !a.full) 8) :
    Committed s t (a.merge (draw d e nonce)) := by
  obtain ⟨slots,full⟩ := merge_packed old d e nonce x (sWords s) point signature input p.slot false
  have mem := copied.memory
  rw [start.stack,start.memory,q.stack,q.memory,p.stack] at mem
  have stack := copied.stack.trans (start.stack.trans (q.stack.trans p.stack))
  constructor
  · rw [stack,mem];exact slots
  · rw [full]
    exact (copied.saved 23 (by decide) (by decide)).trans ((start.saved 23 (by decide)).trans q.full)
  · rw [copied.pc,start.pc,q.pc,p.pc];simp [BitVec.add_assoc]
  · exact stack
  · exact copied.live.trans (start.live.trans q.live)
  · exact (copied.saved 21 (by decide) (by decide)).trans ((start.saved 21 (by decide)).trans
      (q.output.trans p.output))
  · exact (copied.saved 24 (by decide) (by decide)).trans ((start.saved 24 (by decide)).trans
      (q.counter.trans p.counter))
  · exact (copied.saved 26 (by decide) (by decide)).trans ((start.saved 26 (by decide)).trans
      (q.pool.trans p.pool))
  · exact (copied.saved 18 (by decide) (by decide)).trans ((start.saved 18 (by decide)).trans
      (q.platform.trans p.platform))
  · intro addr ha hb
    rw [mem,Copy.outside _ _ _ _ _ (by decide) _ ha]
    exact p.slot.outside _ hb

theorem candidate_choice {s u : State} {a : Slots} {nonce : Nat} {x : Words}
    (h : SelectionInput s a.full (valid nonce) (nonzero (reduceOrder x))) (p : Packed s u) :
    SelectionResult u (runDecoded selectCode u) a.full (eligible nonce x (sWords s)) := by
  have q := selection_effect (p.selection h)
  rw [p.words] at q
  exact q

theorem candidate_copy {s t : State} {old fresh} (h : SelectionResult s t old fresh)
    (access : ∀ i < 8, CanCopy t.mem t.sp i) :
    CopyReady (runDecoded copyStart t) (fresh && !old) := by
  have start := copy_start_effect t
  refine ⟨start.cursor,(start.saved 22 (by decide)).trans h.take,start.src,start.dst,?_⟩
  rw [start.memory,start.stack]
  exact access

end Crypto.Secp256k1.Sign.ARM64
