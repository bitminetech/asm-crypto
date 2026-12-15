import Proofs.Secp256k1PointMul.X86EntryCopy

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointAdd.X86_64 (source destination)
open Crypto.P256.PointLoad.X86_64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

def zeroX (s : Cpu) := execute (zeroCoordinate 0) (copiedCPU s)
def oneY (s : Cpu) := execute copyOne (zeroX s)
def zeroZ (s : Cpu) := execute (zeroCoordinate 64) (oneY s)
def entered (s : Cpu) := execute seedIndex (zeroZ s)

def zeroXEvents (s : Cpu) := copiedEvents s ++ parentTrace (zeroCoordinate 0) (copiedCPU s)
def oneYEvents (s : Cpu) := zeroXEvents s ++ parentTrace copyOne (zeroX s)
def zeroZEvents (s : Cpu) := oneYEvents s ++ parentTrace (zeroCoordinate 64) (oneY s)
def entryEvents (s : Cpu) := zeroZEvents s ++ parentTrace seedIndex (zeroZ s)

theorem zero_initial_x {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    EntryFrame base a s (zeroX s) (zeroXEvents s) ∧
    (zeroX s).rip = base + 208#64 ∧ Pointers base s (zeroX s) ∧
    (zeroX s).regs = (copiedCPU s).regs ∧
    byteView (zeroX s).mem = writeWords (byteView (copiedCPU s).mem) ((copiedCPU s).regs.get .rsp) (fun _ => 0#64) 4 ∧
    ∀ p, ¬(regionSlice (frame s) 568 32).Contains p → (zeroX s).mem.read p = (copiedCPU s).mem.read p := by
  obtain ⟨prior, pc, refs, _⟩ := copy_initial c
  obtain ⟨next, regs, advanced, mem, kept⟩ := EntryFrame.zero_local c prior 0 (by decide)
    173 pc boundary_checked.2.2.2.1
  have registers : (zeroX s).regs = (copiedCPU s).regs := regs
  have same (r : GPR) : (zeroX s).regs.get r = (copiedCPU s).regs.get r :=
    congrArg (fun rs : Regs => rs.get r) registers
  refine ⟨next, ?_, ⟨(same _).trans refs.output, (same _).trans refs.scalar,
    (same _).trans refs.point, (same _).trans refs.pool⟩, registers, ?_, kept⟩
  · have newPC : (zeroX s).rip = (copiedCPU s).rip + 35#64 := advanced
    rw [newPC, pc, BitVec.add_assoc]
    rfl
  · simpa only [BitVec.add_zero] using mem

theorem copy_initial_y {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    EntryFrame base a s (oneY s) (oneYEvents s) ∧
    (oneY s).rip = base + 244#64 ∧ Pointers base s (oneY s) ∧
    LocalCopy s (zeroX s) (oneY s) copyOneLayout 4 := by
  obtain ⟨prior, pc, refs, _, _, _⟩ := zero_initial_x c
  let t := zeroX s
  have src : source copyOneLayout t = regionSlice (tableAt base) 40 96 := by
    unfold source regionSlice
    rw [show t.regs.get copyOneLayout.fromReg = (tableAt base).base from refs.pool]
    rfl
  have dst : destination copyOneLayout t = regionSlice (frame s) (568 + 32) 96 :=
    congrArg (fun p => (⟨p, 96⟩ : Region)) (local_base prior.stack 32).symm
  have table := c.tableRead
  have readable : Readable a (source copyOneLayout t) := by
    rw [src]
    exact ⟨regionSlice_valid _ _ _ table.valid (by change 136 ≤ 304; decide),
      fun p h => table.grant p (regionSlice_inside _ _ _ table.valid (by change 136 ≤ 304; decide) p h)⟩
  have separate : (destination copyOneLayout t).Disjoint (source copyOneLayout t) := by
    rw [src, dst]
    exact disjoint_subsets c.frameTable
      (regionSlice_inside _ 600 96 c.stackRead.valid (by change 696 ≤ 912; decide))
      (regionSlice_inside _ 40 96 table.valid (by change 136 ≤ 304; decide))
  obtain ⟨after, copied⟩ := EntryFrame.copy_local c prior copyOneLayout 4 32 (by decide) readable dst
    (by decide) separate 208 pc boundary_checked.2.2.2.2.1
  have regs := copied.effects.registers
  refine ⟨after, ?_, ⟨(regs _ (by decide)).trans refs.output, (regs _ (by decide)).trans refs.scalar,
    (regs _ (by decide)).trans refs.point, (regs _ (by decide)).trans refs.pool⟩, copied⟩
  have newPC : (oneY s).rip = (zeroX s).rip + 36#64 := copied.effects.pc
  rw [newPC, pc, BitVec.add_assoc]
  rfl

theorem zero_initial_z {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    EntryFrame base a s (zeroZ s) (zeroZEvents s) ∧
    (zeroZ s).rip = base + 280#64 ∧ Pointers base s (zeroZ s) ∧
    (zeroZ s).regs = (oneY s).regs ∧
    byteView (zeroZ s).mem = writeWords (byteView (oneY s).mem) ((oneY s).regs.get .rsp + 64#64) (fun _ => 0#64) 4 ∧
    ∀ p, ¬(regionSlice (frame s) 632 32).Contains p → (zeroZ s).mem.read p = (oneY s).mem.read p := by
  obtain ⟨prior, pc, refs, _⟩ := copy_initial_y c
  obtain ⟨next, regs, advanced, mem, kept⟩ := EntryFrame.zero_local c prior 64 (by decide)
    244 pc boundary_checked.2.2.2.2.2.1
  have reg : (zeroZ s).regs = (oneY s).regs := regs
  have same (r : GPR) : (zeroZ s).regs.get r = (oneY s).regs.get r := congrArg (fun rs : Regs => rs.get r) reg
  refine ⟨next, ?_, ⟨(same _).trans refs.output, (same _).trans refs.scalar,
    (same _).trans refs.point, (same _).trans refs.pool⟩, regs, mem, kept⟩
  have newPC : (zeroZ s).rip = (oneY s).rip + 36#64 := advanced
  rw [newPC, pc, BitVec.add_assoc]
  rfl

private theorem seed_effect (s : Cpu) (live : s.ms = none) :
    execute seedIndex s = {s with regs := s.regs.set .r12 255#64, rip := s.rip + 6#64} := by
  simp only [seedIndex, execute, List.foldl_cons, List.foldl_nil, step, Cpu.stopped, live,
    Option.isSome_none, if_false, Op.lockIllegal, Operand.locked, Bool.false_or, wellFormed2,
    Operand.isMem, Bool.false_and, Bool.not_false, Bool.true_and, if_true, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip]
  rfl

theorem entered_boundary {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    EntryFrame base a s (entered s) (entryEvents s) ∧
    (entered s).rip = base + 286#64 ∧ (entered s).regs.get .r12 = 255#64 ∧ Pointers base s (entered s) ∧
    (entered s).mem = (zeroZ s).mem := by
  obtain ⟨prior, pc, ready, _, _, _⟩ := zero_initial_z c
  have effect : entered s = {(zeroZ s) with regs := (zeroZ s).regs.set .r12 255#64, rip := (zeroZ s).rip + 6#64} :=
    seed_effect _ prior.live
  have live : (entered s).ms = none := by rw [effect]; exact prior.live
  have step := fragment_replay boundary_checked.2.2.2.2.2.2.1 pc (prior.code c .main) (c.executable .main)
    (by exact ⟨⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩, trivial⟩) live
  have same (r : GPR) (different : r ≠ .r12) : (entered s).regs.get r = (zeroZ s).regs.get r := by
    rw [effect]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm different)
  have memory : (entered s).mem = (zeroZ s).mem := by rw [effect]
  refine ⟨prior.extend step live (same _ (by decide)) (fun p _ => congrArg (fun m : Mem => m.read p) memory),
    ?_, ?_, ⟨(same _ (by decide)).trans ready.output, (same _ (by decide)).trans ready.scalar,
      (same _ (by decide)).trans ready.point, (same _ (by decide)).trans ready.pool⟩, memory⟩
  · rw [effect]
    change (zeroZ s).rip + 6#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · rw [effect]
    simp only [Regs.get_set_same]

end Crypto.Secp256k1.PointMul.X86_64
