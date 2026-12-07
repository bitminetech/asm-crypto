import Proofs.P256PointLoad.RISCVParsing
import Proofs.P256PointLoad.CopyLimbs
import Proofs.P256PointLoad.OtherCopyOne

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Op execute dataEvents dataEvents_append data_grants_of_events)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.PointLoad.ARM64 (SlotValues SlotOwner setSlot)

set_option maxRecDepth 19500
set_option maxHeartbeats 11000000

private theorem word_events (source target : Nat) (s : CPU) :
    dataEvents (copyPiece source target) s =
      [Access.read (s.reg 27 + BitVec.ofNat 64 source) .double,
       Access.write (s.reg 9 + BitVec.ofNat 64 target) .double] := by
  simp (config := {decide := true}) [copyPiece, dataEvents, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.reg_put]

private theorem word_reg (source target : Nat) (s : CPU) (r : Crypto.RISCV64.Reg) (other : r ≠ 5#5) :
    (execute (copyPiece source target) s).reg r = s.reg r := by
  rw [copy_piece_effect]
  change (s.put 5 _).reg r = s.reg r
  by_cases zero : r = 0#5
  · subst r
    rw [Crypto.RISCV64.reg_put]
    exact (Crypto.RISCV64.reg_zero s).symm
  · simp [Crypto.RISCV64.reg_put, zero, other]

theorem copy_events (s : CPU) :
    dataEvents copyOne s = copyOffsets.flatMap (fun pos =>
      [Access.read (s.reg 27 + BitVec.ofNat 64 pos.1) .double,
       Access.write (s.reg 9 + BitVec.ofNat 64 pos.2) .double]) := by
  simp (config := {decide := true}) only [copyOne, copyOffsets, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, dataEvents_append, execute_append, word_events, word_reg,
    show 9#5 ≠ 5#5 by decide, show 27#5 ≠ 5#5 by decide]

private theorem copied_memory (s : CPU) :
    (execute copyOne s).mem = copyLimbs s.mem (s.reg 27 + 40#64) (s.reg 9 + 64#64) := by
  rw [(copy_effect s).memory]
  simp only [copyOffsets, copyMemory, copyLimbs, List.foldl_cons, List.foldl_nil,
    BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]

def oneTrace (s : CPU) : List (List Access) :=
  Crypto.AES128CTR.RISCV64.observations (copyOne.map Crypto.AES128CTR.RISCV64.Op.core) s

theorem take_copy_observed {base : Addr} {c : Invocation base} {s : CPU} {trace} {known : SlotValues}
    (history : Native c c.cpu trace s) (engine : Engine c s) (slots : (workAt c.cpu).Holds s.mem known)
    (site : s.pc = base + 0x346#64) :
    let out := execute copyOne s
    Native c s (oneTrace s) out ∧ Engine c out ∧ out.pc = base + 0x366#64 ∧
      (workAt c.cpu).Holds out.mem (setSlot known .pointZ (montgomery 1)) := by
  let source := regionSlice (tableAt base) 40 32
  let dest := (workAt c.cpu).slot .pointZ
  have validSource := regionSlice_valid (tableAt base) 40 32 c.tableValid (by change 72 ≤ 304; decide)
  have validDest := (work_valid c).slot .pointZ
  have destAddress : dest.base = s.reg 9 + 64#64 := by
    change (outputAt c.cpu).base + 64#64 = s.reg 9 + 64#64
    rw [engine.output]
  have sourceAddress : source.base = s.reg 27 + 40#64 := by
    change (tableAt base).base + 40#64 = s.reg 27 + 40#64
    rw [engine.pool]
  have disjoint : dest.Disjoint source := by
    intro p overlap
    apply c.separated p (.inl ((work_valid c).slot_inside .pointZ p overlap.1))
    exact .inr (.inl (regionSlice_inside (tableAt base) 40 32 c.tableValid
      (by change 72 ≤ 304; decide) p overlap.2))
  have granted := data_grants_of_events copyOne s (fun access occurs => by
    rw [copy_events] at occurs
    obtain ⟨pos, pair, present⟩ := List.mem_flatMap.mp occurs
    have relative : ∀ pos ∈ copyOffsets, ∃ off : Fin 25, pos = (40 + off.val, 64 + off.val) ∧ off.val % 8 = 0 ∧ off.val + 8 ≤ 32 := by
      decide +kernel
    obtain ⟨off, rfl, aligned, fits⟩ := relative pos pair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← sourceAddress]
      exact read_table engine.geometry 40 32 (by decide) (by decide) off aligned fits
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← destAddress]
      exact write_slot engine.geometry .pointZ off aligned fits)
  have image : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment frameImage 0x346
      (copyOne.map Crypto.AES128CTR.RISCV64.Op.core) = true := by decide +kernel
  have path := parent_observed engine.geometry site image granted
  let out := execute copyOne s
  have effect := copy_effect s
  have original : Crypto.P256.ModAdd.ARM64.readLimbs s.mem source.base = oneWords :=
    (read_limbs_on c.tableValid history.keeps_table 40 (by change 72 ≤ 304; decide)).trans c.one
  have write : out.mem = Crypto.P256.ModAdd.ARM64.writeLimbs s.mem dest.base oneWords := by
    rw [show out.mem = _ from copied_memory s, ← sourceAddress, ← destAddress,
      copy_limbs_effect s.mem source dest validSource validDest rfl rfl disjoint, original]
  refine ⟨path, ⟨path.keeps_geometry engine.geometry, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (effect.preserved 18 (by decide)).trans engine.input
  · exact (effect.preserved 9 (by decide)).trans engine.output
  · exact (effect.preserved 27 (by decide)).trans engine.pool
  · exact (effect.preserved 2 (by decide)).trans engine.stack
  · intro p saved
    have gap := caller_outside_delta dest validDest p (fun hit => saved_apart c .pointZ p ⟨hit, saved⟩)
    rw [write]
    exact (writeWords_outside _ _ _ 4 p gap).trans (engine.saved p saved)
  · rw [show out.pc = _ from effect.pc, site]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [write]
    exact record_word (work_valid c) s.mem slots .pointZ _ one_words_value (montgomery_range 1)

theorem take_copy {base : Addr} {c : Invocation base} {s : CPU} {trace} {known : SlotValues}
    (history : Native c c.cpu trace s) (engine : Engine c s) (slots : (workAt c.cpu).Holds s.mem known)
    (site : s.pc = base + 0x346#64) :
    let out := execute copyOne s
    ∃ events, Native c s events out ∧ Engine c out ∧ out.pc = base + 0x366#64 ∧
      (workAt c.cpu).Holds out.mem (setSlot known .pointZ (montgomery 1)) :=
  ⟨_, take_copy_observed history engine slots site⟩

end Crypto.P256.PointLoad.RISCV64
