import Proofs.BlsPsi.RISCVThroughScan

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.BlsPsi2.RISCV64 (scanMany scan_many)
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded observations observations_append)
open Crypto.BlsPsi2.RISCVScalar (addImmediate writeSaves)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)

private theorem word_slot {s : CPU} {off : Addr} {r : Reg} (member : (off,r) ∈ psiSavedSlots) :
    (⟨s.reg 2-400#64+off,8⟩ : Region) = regionSlice (frame s) (1648+off.toNat) 8 ∧
      1648+off.toNat+8 ≤ 2048 := by
  have checked : psiSavedSlots.all (fun pair => decide (pair.1.toNat+8 ≤ 400)) = true := by decide +kernel
  have room : off.toNat+8 ≤ 400 := of_decide_eq_true (List.all_eq_true.mp checked _ member)
  refine ⟨?_,by omega⟩
  rw [stack_base]
  change (⟨(frame s).base+1648#64+off,8⟩ : Region) =
    ⟨(frame s).base+BitVec.ofNat 64 (1648+off.toNat),8⟩
  rw [BitVec.add_assoc,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem words_outside {base : Addr} (c : Invocation base) (m : Arm64.Memory)
    (slots : List (Addr × Reg)) (subset : ∀ i ∈ slots, i ∈ psiSavedSlots)
    (p : Addr) (outside : ¬(frame c.cpu).Contains p) :
    (slots.foldl (fun mem (o,r) => mem.write64 (c.cpu.reg 2-400#64+o) (c.cpu.reg r)) m).cells p =
      m.cells p := by
  induction slots generalizing m with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨off,r⟩ := entry
    obtain ⟨shape,room⟩ := word_slot (s := c.cpu) (subset _ List.mem_cons_self)
    have valid : (⟨c.cpu.reg 2-400#64+off,8⟩ : Region).Valid :=
      shape.symm ▸ regionSlice_valid _ _ _ (frame_valid c) room
    have inside (hit : (⟨c.cpu.reg 2-400#64+off,8⟩ : Region).Contains p) : (frame c.cpu).Contains p :=
      regionSlice_inside _ _ _ (frame_valid c) room p (shape ▸ hit)
    have delta := caller_outside_delta _ valid p (fun h => outside (inside h))
    exact (ih _ (fun i h => subset i (List.mem_cons_of_mem _ h))).trans (write64_cells_outside _ _ _ _ delta)

private theorem cells_congr {m n : Arm64.Memory} (h : m = n) (p : Addr) :
    m.cells p = n.cells p := congrArg (fun memory : Arm64.Memory => memory.cells p) h

attribute [local irreducible] scannedCPU scanCPU savedCPU in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem scanned_outside {base : Addr} (c : Invocation base) (p : Addr) (outside : ¬(frame c.cpu).Contains p) :
    (scannedCPU c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have scan := scan_entry c.cpu
  have read := scan_many (scanCPU c.cpu) scan.count 12 (by decide)
  have loop : (scannedCPU c.cpu).mem = (scanCPU c.cpu).mem := by
    rw [scannedCPU]; exact read.mem
  have memory : (savedCPU c.cpu).mem = writeSaves c.cpu (c.cpu.reg 2-400#64) psiSavedSlots := by
    rw [savedCPU]; exact (frame_effect c.cpu).mem
  have frameOutside := words_outside c c.cpu.mem psiSavedSlots (fun _ h => h) p outside
  change (writeSaves c.cpu (c.cpu.reg 2-400#64) psiSavedSlots).cells p = _ at frameOutside
  exact (cells_congr loop p).trans ((cells_congr scan.memory p).trans ((cells_congr memory p).trans frameOutside))

private theorem save_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations pushFrame s = observations pushFrame t := by
  rw [show pushFrame = reserve ++ spills by rfl,observations_append,observations_append]
  have a : observations reserve s = observations reserve t := by
    exact sized_phase_public push_windows.1 (by decide +kernel) pc (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  have b : (runDecoded reserve s).pc = (runDecoded reserve t).pc := by
    change s.pc+2#64 = t.pc+2#64
    rw [pc]
  have c : (runDecoded reserve s).reg 2 = (runDecoded reserve t).reg 2 := by
    change ((s.advance 2).put 2 (s.reg 2+(-400#64))).reg 2 =
      ((t.advance 2).put 2 (t.reg 2+(-400#64))).reg 2
    rw [sp]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put,if_neg,if_pos]
  rw [a,sized_phase_public push_windows.2 (by decide +kernel) b]
  intro r member
  change r ∈ ([2] : List Reg) at member
  obtain rfl := List.mem_singleton.mp member
  exact c

theorem scan_same {s t : CPU} (same : SamePublic s t) : headTrace s = headTrace t := by
  obtain ⟨pc,sp,point,_,_⟩ := same
  have setupPC : (savedCPU s).pc = (savedCPU t).pc := by
    exact (frame_effect s).pc.trans ((congrArg (· + 28#64) pc).trans (frame_effect t).pc.symm)
  have arguments : observations scanArgs (savedCPU s) = observations scanArgs (savedCPU t) :=
    sized_phase_public (by decide +kernel : sizedPhaseChecked 400 [] [] scanArgs = true)
      (by decide +kernel) setupPC (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  rw [headTrace,headTrace,save_public pc sp,arguments,pc,point]

end Crypto.BlsPsi.RISCV64
