import Proofs.Secp256k1Sign.RISCVChoiceReplay

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.P256.ModAdd (Words)
open Crypto.Secp256k1.PublicKey (valid)
open EthLib.Cryptography.Secp256k1 (Fn)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

attribute [local irreducible] runOps generatorX scalarCalls

structure Committed (s t : CPU) (a : Slots) : Prop where
  slots : SlotsAt t.mem (t.reg 2) a
  full : t.reg 20 = bit64 a.full
  pc : t.pc = s.pc + 106#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 19 = s.reg 19
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25
  outside : ∀ p, 64 ≤ (p - (s.reg 2 + 128#64)).toNat →
    32 ≤ (p - (s.reg 2 + 744#64)).toNat → t.mem.cells p = s.mem.cells p

theorem commit_selection {s u v t : CPU} {a : Slots} {d e : Fn} {nonce : Nat} {x : Words}
    (old : SlotsAt s.mem (s.reg 2) a)
    (point : x.value = generatorX (operand nonce))
    (signature : (sWords s).value = scalarCalls (x.value % order) d.val e.val (operand nonce).val)
    (input : (readLimbs s.mem (s.reg 2 + 712#64)).value = x.value)
    (p : Packed s u) (q : SelectionResult u v a.full (eligible nonce x (sWords s)))
    (copied : CopyView v t (eligible nonce x (sWords s) && !a.full) 8) :
    Committed s t (a.merge (draw d e nonce)) := by
  obtain ⟨slots,full⟩ := merge_packed old d e nonce x (sWords s) point signature input p.slot false
  have mem := copied.memory
  rw [q.stack,q.memory,p.stack] at mem
  have stack := copied.stack.trans (q.stack.trans p.stack)
  constructor
  · rw [stack,mem];exact slots
  · rw [full]
    exact (copied.saved 20 (by decide) (by decide)).trans q.full
  · rw [copied.pc,q.pc,p.pc];simp [BitVec.add_assoc]
  · exact stack
  · exact (copied.saved 19 (by decide) (by decide)).trans
      (q.output.trans p.output)
  · exact (copied.saved 21 (by decide) (by decide)).trans
      (q.counter.trans p.counter)
  · exact (copied.saved 25 (by decide) (by decide)).trans
      (q.pool.trans p.pool)
  · intro addr ha hb
    rw [mem,Copy.outside _ _ _ _ _ (by decide) _ ha]
    exact p.slot.outside _ hb

theorem candidate_choice {s u : CPU} {a : Slots} {nonce : Nat} {x : Words}
    (h : SelectionInput s a.full (valid nonce) (nonzero (reduceOrder x))) (p : Packed s u) :
    SelectionResult u (runOps selectCode u) a.full (eligible nonce x (sWords s)) := by
  have q := selection_effect (p.selection h)
  rw [p.words] at q
  exact q

end Crypto.Secp256k1.Sign.RISCV64
