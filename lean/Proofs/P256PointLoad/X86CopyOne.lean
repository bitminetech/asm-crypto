import Proofs.P256PointLoad.X86Parsing
import Proofs.P256PointLoad.CopyLimbs
import Proofs.P256PointLoad.OtherCopyOne
import Proofs.P256PointLoad.X86Trace

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (DataAccess caller_outside_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (localAccesses dataEvents dataEvents_append data_grants_of_events)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.PointLoad.ARM64 (SlotValues setSlot)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem word_events (source target : Nat) (s : Cpu) (live : s.ms = none) :
    dataEvents (copyPiece source target) s =
      some [⟨false, s.regs.get .r15 + BitVec.ofNat 64 source, 8⟩,
            ⟨true, s.regs.get .rbx + BitVec.ofNat 64 target, 8⟩] := by
  let read : Instr := ⟨.mov .q (.reg .rax) (.mem (fromReg .r15 (BitVec.ofNat 64 source))), 4⟩
  let write : Instr := ⟨.mov .q (.mem (fromReg .rbx (BitVec.ofNat 64 target))) (.reg .rax), 4⟩
  have accessed : localAccesses s read = some [⟨false, s.regs.get .r15 + BitVec.ofNat 64 source, 8⟩] := by
    simp [read, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]
  have changed : localAccesses (step read s) write = some [⟨true, s.regs.get .rbx + BitVec.ofNat 64 target, 8⟩] := by
    show localAccesses (step ⟨.mov .q (.reg .rax) (.mem (fromReg .r15 (BitVec.ofNat 64 source))), 4⟩ s) write = _
    rw [step_mov_reg_mem _ _ _ live rfl]
    simp [write, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  change dataEvents [read, write] s = _
  simp only [dataEvents, accessed, changed, Option.bind_some, Option.map_some, List.append_nil]
  rfl

private theorem word_reg (source target : Nat) (s : Cpu) (live : s.ms = none) (r : GPR) (other : r ≠ .rax) :
    (execute (copyPiece source target) s).regs.get r = s.regs.get r := by
  rw [copy_piece_effect _ _ _ live]
  exact Regs.get_set_ne _ _ _ _ (Ne.symm other)

private theorem word_live (source target : Nat) (s : Cpu) (live : s.ms = none) :
    (execute (copyPiece source target) s).ms = none := by rw [copy_piece_effect _ _ _ live]; exact live

theorem copy_events (s : Cpu) (live : s.ms = none) :
    dataEvents copyOne s = some (copyOffsets.flatMap (fun pos =>
      [⟨false, s.regs.get .r15 + BitVec.ofNat 64 pos.1, 8⟩,
       ⟨true, s.regs.get .rbx + BitVec.ofNat 64 pos.2, 8⟩])) := by
  simp only [copyOne, copyOffsets, List.flatMap_cons, List.flatMap_nil, List.append_nil, dataEvents_append]
  have first := word_live 40 64 s live
  have second := word_live 48 72 _ first
  have third := word_live 56 80 _ second
  simp only [word_events _ _ _ live, word_events _ _ _ first, word_events _ _ _ second, word_events _ _ _ third,
    Option.bind_some, Option.map_some, List.append_assoc]
  have one (r : GPR) (h : r ≠ .rax) := word_reg 40 64 s live r h
  have two (r : GPR) (h : r ≠ .rax) := (word_reg 48 72 _ first r h).trans (one r h)
  have three (r : GPR) (h : r ≠ .rax) := (word_reg 56 80 _ second r h).trans (two r h)
  rw [one .r15 (by decide), one .rbx (by decide), two .r15 (by decide), two .rbx (by decide),
    three .r15 (by decide), three .rbx (by decide)]

private theorem copied_memory (s : Cpu) (live : s.ms = none) :
    byteView (execute copyOne s).mem = copyLimbs (byteView s.mem) (s.regs.get .r15 + 40#64) (s.regs.get .rbx + 64#64) := by
  rw [(copy_effect s live).memory]
  simp only [copyOffsets, copyMemory, copyLimbs, List.foldl_cons, List.foldl_nil, byteView_write64, byteView_read64,
    BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]

def oneTrace (s : Cpu) : List Crypto.X86_64.Event := parentTrace copyOne s

theorem one_trace_length (s : Cpu) : (oneTrace s).length = 8 := by
  rw [oneTrace, parent_trace_length]
  decide +kernel

theorem copy_public {s t : Cpu} (same : PublicAddresses s t) (a : s.ms = none) (b : t.ms = none) :
    oneTrace s = oneTrace t := by
  apply parent_public copy_checked same.pc (copy_effect s a).running (copy_effect t b).running
  rw [copy_events s a, copy_events t b, same.constants, same.output]

theorem take_copy_observed {base : Val} {c : Invocation base} {s : Cpu} {trace} {known : SlotValues}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) (engine : Engine c s)
    (slots : (workAt c.cpu).Holds (byteView s.mem) known) (site : s.rip = base + 0x100#64) :
    let out := execute copyOne s
    LinkedReplay (family base) c.authority s (oneTrace s) out ∧ Engine c out ∧ out.rip = base + 0x120#64 ∧
      (workAt c.cpu).Holds (byteView out.mem) (setSlot known .pointZ (montgomery 1)) := by
  let source := regionSlice (tableAt base) 40 32
  let dest := (workAt c.cpu).slot .pointZ
  have validSource := regionSlice_valid (tableAt base) 40 32 c.readConstants.valid (by change 72 ≤ 304; decide)
  have validDest := (work_valid c).slot .pointZ
  have destAddress : dest.base = s.regs.get .rbx + 64#64 := by
    change (outputAt c.cpu).base + 64#64 = s.regs.get .rbx + 64#64
    rw [engine.output]
  have sourceAddress : source.base = s.regs.get .r15 + 40#64 := by
    change (tableAt base).base + 40#64 = s.regs.get .r15 + 40#64
    rw [engine.pool]
  have disjoint : dest.Disjoint source := by
    intro p overlap
    apply c.separated p (.inl ((work_valid c).slot_inside .pointZ p overlap.1))
    exact .inr (.inl (regionSlice_inside (tableAt base) 40 32 c.readConstants.valid
      (by change 72 ≤ 304; decide) p overlap.2))
  have granted := data_grants_of_events (copy_events s engine.running) (fun access occurs => by
    obtain ⟨pos, pair, present⟩ := List.mem_flatMap.mp occurs
    have relative : ∀ pos ∈ copyOffsets, ∃ off : Fin 25, pos = (40 + off.val, 64 + off.val) ∧ off.val + 8 ≤ 32 := by
      decide +kernel
    obtain ⟨off, rfl, fits⟩ := relative pos pair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · rw [engine.pool]
      exact permits_read c.readConstants (40 + off.val) 8 (by change 40 + off.val + 8 ≤ 304; omega)
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← destAddress]
      exact permits_write (slot_write c .pointZ) off 8 fits)
  have executable : Crypto.Poly1305.X86_64.CodeAuthority frameImage base c.authority :=
    ⟨(c.executable .parent).code, (c.executable .parent).separate⟩
  have effect := copy_effect s engine.running
  obtain ⟨events, replay⟩ := path_replay copy_checked site (engine.images .parent) executable granted effect.running
  let out := execute copyOne s
  have run : LinkedReplay (family base) c.authority s (oneTrace s) out := by
    unfold oneTrace
    rw [← parent_trace replay]
    exact parent_linked replay
  have original : Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) source.base = oneWords :=
    (read_limbs_on c.readConstants.valid (history_keeps_table history) 40 (by change 72 ≤ 304; decide)).trans
      ((field_read_view _ _).symm.trans c.one)
  have write : byteView out.mem = Crypto.P256.ModAdd.ARM64.writeLimbs (byteView s.mem) dest.base oneWords := by
    rw [show byteView out.mem = _ from copied_memory s engine.running, ← sourceAddress, ← destAddress,
      copy_limbs_effect (byteView s.mem) source dest validSource validDest rfl rfl disjoint, original]
  refine ⟨run, ⟨fun image => run.keeps_code (c.executable image) (engine.images image),
    (effect.preserved .rbp (by decide)).trans engine.input, (effect.preserved .rbx (by decide)).trans engine.output,
    (effect.preserved .r15 (by decide)).trans engine.pool, (effect.preserved .rsp (by decide)).trans engine.stack,
    effect.running, ?_⟩, ?_, ?_⟩
  · intro p saved
    have gap := caller_outside_delta dest validDest p (fun hit => saved_apart c .pointZ p ⟨hit, saved⟩)
    rw [← byteView_read out.mem p, write]
    exact (read8_of_cell _ (writeWords_outside _ _ _ 4 p gap)).trans (engine.saved p saved)
  · rw [show out.rip = _ from effect.rip, site]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [write]
    exact record_word (work_valid c) (byteView s.mem) slots .pointZ _ one_words_value (montgomery_range 1)

theorem take_copy {base : Val} {c : Invocation base} {s : Cpu} {trace} {known : SlotValues}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) (engine : Engine c s)
    (slots : (workAt c.cpu).Holds (byteView s.mem) known) (site : s.rip = base + 0x100#64) :
    let out := execute copyOne s
    ∃ events, LinkedReplay (family base) c.authority s events out ∧ Engine c out ∧ out.rip = base + 0x120#64 ∧
      (workAt c.cpu).Holds (byteView out.mem) (setSlot known .pointZ (montgomery 1)) :=
  ⟨_, take_copy_observed history engine slots site⟩

end Crypto.P256.PointLoad.X86_64
