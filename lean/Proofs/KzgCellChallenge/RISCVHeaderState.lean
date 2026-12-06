import Proofs.KzgCellChallenge.RISCVFrame
import Proofs.KzgCellChallenge.HashCall

set_option maxHeartbeats 3500000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_reg enteredFrame_sp enteredFrame_pc)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.RISCV64 (Op execute)

def framed (s : CPU) : CPU := enteredFrame .key s
def countLoaded (s : CPU) : CPU := execute arguments (framed s)
def sized (s : CPU) : CPU := execute lengths (countLoaded s)
def headerStart (s : CPU) : CPU := execute stores (sized s)

structure CountState {image : Image} {base : Addr} (c : Invocation image base) (s : CPU) : Prop where
  view : MemoryView c s.mem
  request : s.reg 18#5 = c.request.base
  result : s.reg 9#5 = c.cpu.reg 10#5
  work : s.reg 19#5 = c.cpu.reg 12#5
  commitments : s.reg 20#5 = BitVec.ofNat 64 c.args.commitments.size
  entries : s.reg 21#5 = BitVec.ofNat 64 c.args.entries.size
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 112#64

set_option maxRecDepth 8192 in
theorem arguments_loaded {image : Image} {base : Addr} (c : Invocation image base) :
    CountState c (countLoaded c.cpu) := by
  have view := frame_view c
  have request : (framed c.cpu).reg 11#5 = c.request.base := by
    change (enteredFrame .key c.cpu).reg 11#5 = _
    rw [enteredFrame_reg _ _ _ (by decide), c.requestAddress]
  have m : (framed c.cpu).mem.read64 c.request.base =
      BitVec.ofNat 64 c.args.commitments.size := by
    have h : (framed c.cpu).mem.read64 (c.request.base + 0#64) =
        BitVec.ofNat 64 c.args.commitments.size := view.requestWord 0
    simpa only [BitVec.add_zero] using h
  have n : (framed c.cpu).mem.read64 (c.request.base + 16#64) =
      BitVec.ofNat 64 c.args.entries.size := by
    exact view.requestWord 2
  unfold countLoaded
  rw [arguments_effect]
  refine ⟨view, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) [cursorState, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
      request, m, n]
  all_goals
    change (enteredFrame .key c.cpu).reg _ = _
    first | exact enteredFrame_reg _ _ _ (by decide) | exact enteredFrame_sp _ _

theorem sized_count {image : Image} {base : Addr} (c : Invocation image base) :
    (sized c.cpu).reg 6#5 = BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size) := by
  have args := arguments_loaded c
  unfold sized
  rw [lengths_effect]
  simp (config := {decide := true}) [lengthState, Crypto.RISCV64.reg_put, lengthWord,
    args.commitments, args.entries, BitVec.ofNat_add, BitVec.ofNat_mul]
  bv_omega

theorem sized_arguments {image : Image} {base : Addr} (c : Invocation image base) :
    CountState c (sized c.cpu) := by
  let t := countLoaded c.cpu
  have state := arguments_loaded c
  have keep (r : Crypto.RISCV64.Reg) (w : lengths.all (fun op => !(op.target == some r)) = true) :
      (sized c.cpu).reg r = t.reg r :=
    execute_keeps_register lengths t r w
  have lengthMem (s : CPU) : (execute lengths s).mem = s.mem := by rw [lengths_effect]; rfl
  have mem : (sized c.cpu).mem = t.mem := lengthMem t
  exact ⟨mem.symm ▸ state.view,
    (keep _ (by decide)).trans state.request, (keep _ (by decide)).trans state.result,
    (keep _ (by decide)).trans state.work, (keep _ (by decide)).trans state.commitments,
    (keep _ (by decide)).trans state.entries, (keep _ (by decide)).trans state.stack⟩

theorem metadata_memory {image : Image} {base : Addr} (c : Invocation image base) :
    let work := c.cpu.reg 12#5
    let count := BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size)
    (headerStart c.cpu).mem = (((sized c.cpu).mem.write64 (work + 16#64) count).write64 work
      (BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size))).write64 (work + 8#64) 24#64 := by
  have state := sized_arguments c
  unfold headerStart
  rw [stores_effect]
  simp only [storedState, Crypto.RISCV64.memory_write, state.work, sized_count]
  congr 2
  simp only [inputExtent, BitVec.ofNat_add]
  bv_omega

theorem metadata_view {image : Image} {base : Addr} (c : Invocation image base) :
    MemoryView c (headerStart c.cpu).mem := by
  let work := c.args.work (c.cpu.reg 12#5)
  let count := BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size)
  let size := BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size)
  have listed : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [work, exclusive]
  have fits (n : Nat) (bound : n ≤ 16) : n + 8 * 1 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold workExtent inputExtent
    omega
  obtain ⟨a, _⟩ := (sized_arguments c).view.updated listed 16 1 (fits _ (by decide)) (fun _ => count)
  obtain ⟨b, _⟩ := a.updated listed 0 1 (fits _ (by decide)) (fun _ => size)
  obtain ⟨d, _⟩ := b.updated listed 8 1 (fits _ (by decide)) (fun _ => 24#64)
  rw [metadata_memory c]
  simpa [writeWords, work] using d

end Crypto.Kzg.CellChallenge.RISCV64
