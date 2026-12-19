import Proofs.Secp256k1Sign.X86CopyStart

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.P256.ModAdd (Words)
open Crypto.Secp256k1.PublicKey (valid)
open EthLib.Cryptography.Secp256k1 (Fn)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

attribute [local irreducible] runOps generatorX scalarCalls

structure Committed (s t : Cpu) (a : Slots) : Prop where
  slots : SlotsAt (byteView t.mem) (t.regs.get .rsp) a
  full : t.regs.get .r12 = bit64 a.full
  pc : t.rip = s.rip + 133#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  output : t.regs.get .r14 = s.regs.get .r14
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15
  outside : ∀ p, 64 ≤ (p - (s.regs.get .rsp + 128#64)).toNat →
    32 ≤ (p - (s.regs.get .rsp + 744#64)).toNat → (byteView t.mem).cells p = (byteView s.mem).cells p

theorem commit_selection {s u v w t : Cpu} {a : Slots} {d e : Fn} {nonce : Nat} {x : Words}
    (old : SlotsAt (byteView s.mem) (s.regs.get .rsp) a)
    (point : x.value = generatorX (operand nonce))
    (signature : (sWords s).value = scalarCalls (x.value % order) d.val e.val (operand nonce).val)
    (input : (readLimbs (byteView s.mem) (s.regs.get .rsp + 712#64)).value = x.value)
    (p : Packed s u) (q : SelectionResult u v a.full (eligible nonce x (sWords s)))
    (start : CopyStarted v w) (copied : CopyView w t (eligible nonce x (sWords s) && !a.full) 8) :
    Committed s t (a.merge (draw d e nonce)) := by
  obtain ⟨slots,full⟩ := merge_packed old d e nonce x (sWords s) point signature input p.slot true
  have mem := copied.memory
  rw [start.stack,start.memory,q.stack,q.memory,p.stack] at mem
  have stack := copied.stack.trans (start.stack.trans (q.stack.trans p.stack))
  constructor
  · rw [stack,mem];exact slots
  · rw [full]
    exact (copied.saved .r12 (by decide) (by decide) (by decide)).trans ((start.saved .r12 (by decide)).trans q.full)
  · rw [copied.pc,start.pc,q.pc,p.pc];simp [BitVec.add_assoc]
  · exact stack
  · exact copied.live
  · exact (copied.saved .r14 (by decide) (by decide) (by decide)).trans ((start.saved .r14 (by decide)).trans
      (q.output.trans p.output))
  · exact (copied.saved .r13 (by decide) (by decide) (by decide)).trans ((start.saved .r13 (by decide)).trans
      (q.counter.trans p.counter))
  · exact (copied.saved .r15 (by decide) (by decide) (by decide)).trans ((start.saved .r15 (by decide)).trans
      (q.pool.trans p.pool))
  · intro addr ha hb
    rw [mem,Copy.outside _ _ _ _ _ (by decide) _ ha]
    exact p.slot.outside _ hb

theorem candidate_choice {s u : Cpu} {a : Slots} {nonce : Nat} {x : Words}
    (h : SelectionInput s a.full (valid nonce) (nonzero (reduceOrder x))) (p : Packed s u) :
    SelectionResult u (runOps selectCode u) a.full (eligible nonce x (sWords s)) := by
  have q := selection_effect (p.selection h)
  rw [p.words] at q
  exact q

theorem candidate_copy {s t : Cpu} {old fresh} (h : SelectionResult s t old fresh)
    (target : canonical (t.rip + 2#64) = true) :
    CopyReady (runOps copyStart t) (fresh && !old) := by
  have start := copy_start_effect t h.live
  refine ⟨start.cursor,(start.saved .rbp (by decide)).trans h.take,start.live,?_⟩
  rw [start.pc]
  exact target

end Crypto.Secp256k1.Sign.X86_64
