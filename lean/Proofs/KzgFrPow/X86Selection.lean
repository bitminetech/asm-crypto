import Proofs.KzgFrPow.X86DisjointStep

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (DataAccess caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells writeWords_word)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted constantWord correctionConstants)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem square_copy_grants {base : Val} {a : Authority} {s : Cpu} (r : RoundMemory base a s)
    (live : s.ms = none) : PowGrants a copySquare s := by
  have read (off : Nat) (fits : off + 16 ≤ 32) :
      DataPermitted a ⟨false, (localTemporary s).base + BitVec.ofNat 64 off, 16⟩ :=
    region_data a _ r.temp_extent false
      (fun p h => r.scratchRead p (regionSlice_inside _ 112 32 r.span (by change 144 ≤ 144; decide) p h)) off 16 fits
  have write (off : Nat) (fits : off + 16 ≤ 32) :
      DataPermitted a ⟨true, (localAccumulator s).base + BitVec.ofNat 64 off, 16⟩ :=
    region_data a _ r.acc_extent true
      (fun p h => r.scratchWrite p (regionSlice_inside _ 48 32 r.span (by change 80 ≤ 144; decide) p h)) off 16 fits
  have read0 := read 0 (by decide)
  have read16 := read 16 (by decide)
  have write0 := write 0 (by decide)
  have write16 := write 16 (by decide)
  rw [temp_address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at read0
  rw [temp_address, BitVec.add_assoc] at read16
  rw [local_acc_address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at write0
  rw [local_acc_address] at write16
  have trace := copy_square_accesses s live
  have e (u : Cpu) (op : Instr) (d : DataAccess)
      (atOp : powAccessed u op = some [d]) (grant : DataPermitted a d) :
      ∃ data, powAccessed u op = some data ∧ ∀ x ∈ data, DataPermitted a x :=
    ⟨[d], atOp, fun _ member => (List.mem_singleton.mp member).symm ▸ grant⟩
  simp only [copySquare, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.cons.injEq] at trace
  rcases trace with ⟨w, x, y, z, _⟩
  exact ⟨e _ _ _ w read0, e _ _ _ x write0, e _ _ _ y read16, e _ _ _ z write16, trivial⟩

theorem square_copy_registers (s : Cpu) :
    (squareCopied s).regs = s.regs ∧ (squareCopied s).ms = s.ms ∧ (squareCopied s).rip = s.rip + 23#64 := by
  exact ⟨rfl, rfl, by simp [squareCopied, lowerCopy, Cpu.setRip, Cpu.writeMem128, Cpu.writeMem, Cpu.setXmm, BitVec.add_assoc]⟩

theorem square_copy_value {base : Val} {a : Authority} {s : Cpu} (r : RoundMemory base a s) :
    readLimbs (squareCopied s).mem (accumulator (squareCopied s)) =
      readLimbs s.mem (s.regs.get .rsp + 64#64) := by
  have word (i : Fin 4) :=
    writeWords_word (byteView s.mem) (accumulator s)
      (fun j => (byteView s.mem).read64 (s.regs.get .rsp + 64#64 + BitVec.ofNat 64 (8*j))) 4 i.val i.isLt (by decide)
  have eq := square_copy_registers s
  simp only [readLimbs, accumulator, eq.1, square_written]
  have w0 := word 0
  change (writeWords _ _ _ 4).read64 (s.regs.get .rsp + 0#64) = _ at w0
  simp only [BitVec.add_zero] at w0
  unfold accumulator at w0 word
  have w1 := word 1
  have w2 := word 2
  have w3 := word 3
  simp only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] at w0
  simp only [show BitVec.ofNat 64 (8 * (1 : Fin 4).val) = 8#64 from rfl] at w1
  simp only [show BitVec.ofNat 64 (8 * (2 : Fin 4).val) = 16#64 from rfl] at w2
  simp only [show BitVec.ofNat 64 (8 * (3 : Fin 4).val) = 24#64 from rfl] at w3
  rw [w0, w1, w2, w3]

theorem square_copy_frame {base : Val} {a : Authority} {s : Cpu} (r : RoundMemory base a s)
    (p : Val) (outside : ¬(localAccumulator s).Contains p) :
    (byteView (squareCopied s).mem).cells p = (byteView s.mem).cells p := by
  rw [square_written, ← local_acc_address]
  exact writeWords_outside _ _ _ 4 p (caller_outside_delta _ r.acc_extent p outside)

theorem square_copy_skip (s : Cpu) (live : s.ms = none) (pc : canonical (s.rip + 25#64) = true) :
    step ⟨.jmp (.rel 23#64), 2⟩ s = s.setRip (s.rip + 25#64) := by
  simp [step, Cpu.stopped, live, Cpu.setRipChecked, Cpu.setRip, pc, BitVec.add_assoc]

theorem square_copy_held {base : Val} {a : Authority} {s : Cpu} (r : RoundMemory base a s) :
    readLimbs (squareCopied s).mem (copyAddress (squareCopied s)) = readLimbs s.mem (copyAddress s) := by
  have separate : (localAccumulator s).Disjoint (localCopy s) :=
    regionSlices_disjoint _ 48 32 80 32 r.span (by decide) (by change 112 ≤ 144; decide)
  have read (off : Nat) (fits : off + 8 ≤ 32) :
      (byteView (squareCopied s).mem).read64 ((localCopy s).base + BitVec.ofNat 64 off) =
      (byteView s.mem).read64 ((localCopy s).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset (localCopy s) r.copy_extent (off + j.val)
      (by change off + j.val < 32; have := j.isLt; omega)
    exact square_copy_frame r _ (fun h => separate _ ⟨h, hit⟩)
  have addr : copyAddress (squareCopied s) = copyAddress s := congrArg (fun regs => regs.get .rsp + 32#64) (square_copy_registers s).1
  rw [addr, ← local_copy_address]
  have low : (byteView (squareCopied s).mem).read64 (localCopy s).base = (byteView s.mem).read64 (localCopy s).base := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read 0 (by decide)
  simp only [readLimbs, low, read 8 (by decide), read 16 (by decide), read 24 (by decide)]

def skipCopy : Instr := ⟨.jmp (.rel 23#64), 2⟩

theorem skip_copy_path {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base + 0xdc#64)
    (resources : RoundResources base a s e) :
    LinkedReplay base a s (powEvents [skipCopy] s) (s.setRip (s.rip + 25#64)) := by
  have target : canonical (s.rip + 25#64) = true := by
    rw [pc, BitVec.add_assoc]; exact resources.branch_target 0xf5 (by decide +kernel)
  have shape : Wrapper.power.checkFragment 0xdc [skipCopy] = true := by decide +kernel
  have effect := square_copy_skip s resources.live target
  have grant : PowGrants a [skipCopy] s := ⟨⟨[],rfl,by simp⟩,trivial⟩
  have live : (execute [skipCopy] s).ms = none := by
    change (step skipCopy s).ms = none
    rw [show step skipCopy s = _ from effect]; exact resources.live
  have ran := fragment_replay shape pc resources.code resources.powerExec grant live
  change LinkedReplay base a s (powEvents [skipCopy] s) (step skipCopy s) at ran
  rwa [show step skipCopy s = _ from effect] at ran

end Crypto.Kzg.FrPow.X86_64
