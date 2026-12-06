import Proofs.BlsSecretKey.RISCVSerial
import Proofs.Poly1305.RISCV64LeafPath
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Op Replay LeafImage LeafGrants SameLeafAddresses checkLeafPath leaf_fragment
  leaf_fragment_public execute execute_append loaded)

def entryImage : LeafImage := ⟨instructions, 10, 11, 32, 32, .byte⟩
def compareImage : LeafImage := ⟨instructions, 29, 11, 32, 32, .double⟩
def outputImage : LeafImage := ⟨instructions, 0, 11, 0, 32, .byte⟩

def entryCode : List Op := loadKey ++ combine ++ locate
def compareCode : List Op := compare ++ test

set_option maxRecDepth 18000 in
theorem entry_checked : checkLeafPath entryImage 0 entryCode = true := by decide +kernel

set_option maxRecDepth 18000 in
theorem compare_checked : checkLeafPath compareImage 322 compareCode = true := by decide +kernel

theorem success_checked : checkLeafPath outputImage 410 success = true := by decide +kernel
theorem failure_checked : checkLeafPath outputImage 422 failure = true := by decide +kernel

set_option maxRecDepth 18000 in
theorem entry_effect (s : CPU) :
    let out := execute entryCode s
    out.pc = s.pc + 322#64 ∧ out.reg 29#5 = modulusAddress s ∧ out.mem = s.mem := by
  let a := execute loadKey s
  let b := execute combine a
  let c := execute locate b
  have front := input_effect s
  have middle := combine_effect a
  have tail := locate_effect b
  simp only [entryCode, execute_append]
  change c.pc = _ ∧ c.reg 29#5 = _ ∧ c.mem = _
  refine ⟨?_, ?_, tail.memory.trans (middle.memory.trans front.memory)⟩
  · rw [tail.pc, middle.pc, front.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [tail.address, middle.pc, front.pc, modulusAddress, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem prefix_parts (s : CPU) : execute prefixCode s = execute compareCode (execute entryCode s) := by
  simp only [prefixCode, entryCode, compareCode, execute_append]

attribute [local irreducible] execute

structure Path (base : Addr) (s : CPU) (accepted : Bool) (head check endEvents : List (List Access)) : Prop where
  entry : Replay instructions base s entryCode head (execute entryCode s)
  comparison : Replay instructions base (execute entryCode s) compareCode check (execute prefixCode s)
  delivery : Replay instructions base (execute prefixCode s) (if accepted then success else failure) endEvents
    (execute (path accepted) s)

theorem Path.full {base : Addr} {s : CPU} {accepted head check endEvents}
    (run : Path base s accepted head check endEvents) :
    Replay instructions base s (path accepted) (head ++ check ++ endEvents) (execute (path accepted) s) := by
  have grouped : path accepted = (entryCode ++ compareCode) ++ (if accepted then success else failure) := by
    simp only [path, prefixCode, entryCode, compareCode, List.append_assoc]
  have complete := (run.entry.append run.comparison).append run.delivery
  rwa [← grouped] at complete

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4800000 in
theorem replay {base : Addr} (s : CPU) (pc : s.pc = base) (image : loaded instructions base s)
    (entry : LeafGrants entryImage base s) (constants : s.mem.canRead (modulusAddress s) 32 = true)
    (aligned : (modulusAddress s).toNat % 8 = 0) (linked : validModulus s)
    (accepted : Bool) (valid : accepted = true ↔ validKey s) :
    ∃ head check endEvents, Path base s accepted head check endEvents := by
  obtain ⟨head, first⟩ := leaf_fragment entryImage entry_checked (by simpa using pc) image entry
  let began := execute entryCode s
  let decided := execute prefixCode s
  have cursor : began.pc = s.pc + 322#64 := (entry_effect s).1
  have pool : began.reg 29#5 = modulusAddress s := (entry_effect s).2.1
  have mem : began.mem = s.mem := (entry_effect s).2.2
  have firstOutput : began.reg 11 = s.reg 11 := keeps s _ (by decide +kernel)
  have compareGrants : LeafGrants compareImage base began := by
    refine ⟨entry.baseAligned, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [LeafImage.size, compareImage, entryImage, mem] using entry.codeExec
    · change began.mem.canRead (began.reg 29#5) 32 = true
      rw [mem, pool]
      exact constants
    · change (began.reg 29#5).toNat % 8 = 0
      rw [pool]
      exact aligned
    · simpa only [LeafImage.target, compareImage, entryImage, firstOutput] using entry.targetAligned
    · simpa only [LeafImage.target, compareImage, entryImage, firstOutput, mem] using entry.targetWrite
  have compareImageLoaded : loaded instructions base began := by simpa only [loaded, mem] using image
  obtain ⟨check, middle⟩ := leaf_fragment compareImage compare_checked (by rw [show (execute entryCode s).pc = _ from cursor, pc])
    compareImageLoaded compareGrants
  rw [← prefix_parts s] at middle
  have done := decision s linked
  have endMem : decided.mem = s.mem := done.memory
  have endOutput : decided.reg 11 = s.reg 11 := done.result
  have exit := (serial s linked accepted valid).branchTarget
  have deliveryGrants : LeafGrants outputImage base decided := by
    refine ⟨entry.baseAligned, ?_, rfl, Nat.mod_one _, ?_, ?_⟩
    · simpa only [LeafImage.size, outputImage, entryImage, endMem] using entry.codeExec
    · simpa only [LeafImage.target, outputImage, entryImage, endOutput] using entry.targetAligned
    · simpa only [LeafImage.target, outputImage, entryImage, endOutput, endMem] using entry.targetWrite
  have deliveryImage : loaded instructions base decided := by simpa only [loaded, endMem] using image
  cases accepted
  · have position : decided.pc = base + BitVec.ofNat 64 422 := by
      simpa only [Bool.false_eq_true, if_false, pc] using exit
    obtain ⟨events, last⟩ := leaf_fragment outputImage failure_checked position deliveryImage deliveryGrants
    have folded : execute (path false) s = execute failure decided := by
      rw [path, execute_append, if_neg Bool.false_ne_true]
    exact ⟨head, check, events, first, middle, by rw [folded]; exact last⟩
  · have position : decided.pc = base + BitVec.ofNat 64 410 := by
      simpa only [if_true, pc] using exit
    obtain ⟨events, last⟩ := leaf_fragment outputImage success_checked position deliveryImage deliveryGrants
    have folded : execute (path true) s = execute success decided := by
      rw [path, execute_append, if_pos rfl]
    exact ⟨head, check, events, first, middle, by rw [folded]; exact last⟩

end Crypto.BlsSecretKey.RISCV64
