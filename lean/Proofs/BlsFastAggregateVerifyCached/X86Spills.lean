import Proofs.BlsFastAggregateVerifyCached.X86Registers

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


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint regionSlice_inside)
open Crypto.BlsPairingCheck (read_stored keep_word outside_store)
open Crypto.X86_64 (byteView_write64)

def word (s : Cpu) (off : Nat) := (stack s).body + BitVec.ofNat 64 off

structure Spills (l : Layout) (msg : Input l.hash l.msg) (a : Cpu) (left : Nat)
    (m : Arm64.Memory) : Prop where
  message : m.read64 (word a 288) = msg.region.base
  signature : m.read64 (word a 296) = l.signature
  output : m.read64 (word a 304) = l.output
  remaining : m.read64 (word a 312) = BitVec.ofNat 64 left

variable {m u : Arm64.Memory} {n : Nat}

theorem Spills.kept (p : Spills l msg a n m)
    (same : Unchanged m u (regionSlice (stack a).localFrame 288 32))
    (v : Space l (stack a) msg dst) : Spills l msg a n u := by
  have slot := regionSlice_valid _ 288 32 v.local_valid (by change 288 + 32 ≤ 376;decide)
  have keep (i : Nat) (hi : i + 8 ≤ 32) :
      u.read64 (word a (288 + i)) = m.read64 (word a (288 + i)) := by
    have pos : word a (288 + i) = (regionSlice (regionSlice (stack a).localFrame 288 32) i 8).base := by
      simp only [word,regionSlice,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    rw [pos]
    exact keep_word (fun z h => same z (regionSlice_inside _ _ _ slot hi z h))
      (regionSlice_valid _ _ _ slot hi)
  exact ⟨(keep 0 (by decide)).trans p.message,(keep 8 (by decide)).trans p.signature,
    (keep 16 (by decide)).trans p.output,(keep 24 (by decide)).trans p.remaining⟩

variable (h : Launch l msg dst base fast auth a)
include h

theorem Launch.slot_valid (off : Nat) (hi : off + 8 ≤ 376) :
    (⟨word a off,8⟩ : Region).Valid := regionSlice_valid _ _ _ h.entry.inputs.local_valid hi

theorem Launch.slot_same (m : Arm64.Memory) (i j : Nat) (lt : i+8 ≤ j) (hi : j+8 ≤ 376)
    (x : Address) :
    (m.write64 (word a j) x).read64 (word a i) = m.read64 (word a i) := by
  have sep := regionSlices_disjoint _ i 8 j 8 h.entry.inputs.local_valid lt hi
  exact keep_word (fun p z => outside_store _ _ (h.slot_valid j hi) p (fun y => sep p ⟨z,y⟩))
    (h.slot_valid i (by omega))

theorem Launch.slot_output (m : Arm64.Memory) (i : Nat) (hi : i+8 ≤ 376) :
    (m.write64 l.output 0).read64 (word a i) = m.read64 (word a i) := by
  refine keep_word (fun p z => outside_store _ _ h.entry.inputs.valid.output p (fun y =>
    h.entry.inputs.out p ⟨Stack.local_in h.entry.inputs.room p ?_,y⟩)) (h.slot_valid i hi)
  exact regionSlice_inside _ i 8 h.entry.inputs.local_valid hi p z

theorem Launch.initial_memory :
    memory (initial a) =
      (((((memory (checked a)).write64 (word a 288) msg.region.base).write64
        (word a 296) l.signature).write64 (word a 304) l.output).write64
        l.output 0).write64 (word a 312) (BitVec.ofNat 64 l.table.indices.length) := by
  rw [initial,advanced_memory,h.entry.cleared h.valid,chosen_stack,h.entry.checked_stack,
    (chosen_bindings _).2.2.2,h.entry.count_eq h.valid h.table,staging,spills,
    byteView_write64,byteView_write64,h.entry.checked_stack,h.entry.arg_output h.valid,
    h.entry.arg_message,h.entry.arg_signature]
  rfl

theorem Launch.initial_spills :
    Spills l msg a l.table.indices.length (memory (initial a)) := by
  rw [h.initial_memory]
  constructor
  · rw [h.slot_same _ 288 312 (by decide) (by decide),h.slot_output _ 288 (by decide),
      h.slot_same _ 288 304 (by decide) (by decide),h.slot_same _ 288 296 (by decide) (by decide),
      read_stored]
  · rw [h.slot_same _ 296 312 (by decide) (by decide),h.slot_output _ 296 (by decide),
      h.slot_same _ 296 304 (by decide) (by decide),read_stored]
  · rw [h.slot_same _ 304 312 (by decide) (by decide),h.slot_output _ 304 (by decide),read_stored]
  · exact read_stored _ _ _

theorem Launch.seed_spills (fit : l.fits) (more : l.table.indices ≠ []) :
    Spills l msg a l.table.indices.length (memory (seeded a)) := by
  rw [h.installed fit more]
  have v := h.entry.inputs
  exact h.initial_spills.kept ((v.installs _ _).saved v
    (by change 288+32 ≤ 376;decide) (by decide)) v

#print axioms Spills.kept
#print axioms Launch.slot_valid
#print axioms Launch.slot_same
#print axioms Launch.slot_output
#print axioms Launch.initial_memory
#print axioms Launch.initial_spills
#print axioms Launch.seed_spills

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
